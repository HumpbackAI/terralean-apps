import Memex.KernelApp
import Memex.KernelAppAuth

/-! # Batch scheduling policies as a kernel app (TerraLean benchmark 1)

One cluster of identical processors, jobs that ask for a processor count and a walltime,
and two policies, each a version of the same app:

* `fcfs` (version 1): batsched's `fcfs` at commit 767d322. The oldest waiting job starts
  as soon as it fits; nothing overtakes it.
* `easy` (version 2): batsched's `easy_bf_fast` at commit 767d322, classic EASY
  backfilling. The oldest waiting job (the head) gets a reservation: the earliest time
  enough processors are free if every running job runs to its walltime, and how many
  processors are spare then. A later job may start first only if it ends by the
  reservation or fits in the spare processors.

Both versions keep the same records, so switching policy is an upgrade that keeps the
queue and the running jobs.

**How a policy decides with commands that cannot loop.** The queue (oldest first) and the
running jobs (by walltime end, ties in start order) are linked lists with sentinel
records at both ends. One scheduler call is a short sequence of commands, each of which
looks at one record: `begin_call`, `end_job` for each finished job, `settle`, then one
step at a time (`drain_*`, `walk_*`, `backfill_*`), and `submit_*` for each new job. The
step commands are guarded: in any state at most one of them is allowed (the theorems
`steps_exclusive_*` and `submits_exclusive_*` below), so within a step the caller can only
say "next"; it cannot choose which branch the policy takes. The caller does choose the
order of events, as Batsim does: which jobs ended and which arrived in one call, and that
ends come before arrivals (the app does not refuse an `end_job` after a `submit_*`; the
harness takes the order from Batsim's message). The caller also supplies one thing the
app checks rather than computes: where a starting job goes in the running list
(`witness`), refused unless it is exactly the place after every running job that ends no
later, provided that list is sorted (every start keeps it so; no theorem here states it).

Times are integer microseconds of simulated time, `walltime` included. The app reads no
wall clock: the simulated time is the `at` of `begin_call`. -/

namespace BatsimSched

open Memex Memex.KernelApp

/-! ## Expressions -/

def f (name : String) : Expr := .field name
def n (i : Int) : Expr := .lit (.int i)
def s (v : String) : Expr := .lit (.str v)
def tt : Expr := .lit (.bool true)
def ff : Expr := .lit (.bool false)
/-- `a ≤ b` for two integers. It is false when either is missing or not an integer
(`.not (.lt b a)` would be true then), which the safety theorems below rely on. -/
def le (a b : Expr) : Expr := .or (.lt a b) (.eq a b)
def plusE (a b : Expr) : Expr := .add a b

/-- A horizon sentinel's end: later than any job's. -/
def farEnd : Int := 4611686018427387904

/-! ## Records -/

def int (id : String) (required : Bool := false) : Field := { id, kind := .int, required }
def bool (id : String) : Field := { id, kind := .bool, required := true }
def jobRef (id : String) (required : Bool := false) : Field :=
  { id, kind := .uuid, required, reference := some "job" }
def choice (id : String) (values : List String) : Field :=
  { id, kind := .enum, required := true, enumValues := values }

def phases : List String := ["idle", "drain", "walk", "backfill"]

def cluster : RecordType where
  id := "cluster"
  fields := [int "total" true, int "free" true, int "clock" true,
    choice "phase" phases, choice "after_walk" ["idle", "backfill"],
    bool "ended", bool "has_prio",
    int "exp", int "rem", int "acc", int "need", jobRef "cursor",
    jobRef "qhead" true, jobRef "qtail" true, jobRef "hhead" true, jobRef "htail" true,
    int "started" true, int "finished" true]

def job : RecordType where
  id := "job"
  fields := [{ id := "cluster", kind := .uuid, reference := some "cluster" },
    { id := "name", kind := .str }, int "procs", int "walltime", int "submitted",
    choice "state" ["sentinel", "queued", "running", "done"],
    jobRef "qprev", jobRef "qnext", jobRef "hprev", jobRef "hnext",
    int "hend", int "started_at", int "ended_at"]

/-! ## Bindings -/

def input (alias type name : String) : Binding := { alias, type, source := .input name }
def via (alias origin field : String) : Binding := { alias, type := "job", source := .field origin field }
def theCluster : Binding := input "c" "cluster" "cluster"
def clusterParam : Param := { name := "cluster", kind := .uuid, reference := some "cluster" }
def witnessParam : Param := { name := "witness", kind := .uuid, reference := some "job" }

/-! ## Checks shared by every policy -/

def check (code reason : String) (holds : Expr) : Check := { code, reason, holds }

def inPhase (p : String) : Check :=
  check ("not_" ++ p) ("The cluster is not in its " ++ p ++ " phase.") (.eq (f "c.phase") (s p))

def ownedBy (alias : String) : Check :=
  check "other_cluster" "That job belongs to another cluster." (.eq (f (alias ++ ".cluster")) (f "c.id"))

def isState (alias state code : String) : Check :=
  check code ("That job is not " ++ state ++ ".") (.eq (f (alias ++ ".state")) (s state))

/-- When job `x` would end if it started now. -/
def endOf (x : String) : Expr := .add (f "c.clock") (f (x ++ ".walltime"))

/-- The witness is the running-list place for a job ending at `e`: after every running job
that ends no later, before the first that ends later. -/
def witnessed (e : Expr) : List Check := [
  check "witness_not_running" "Give a running job or the list's head as the witness."
    (.or (.eq (f "a.state") (s "running")) (.eq (f "a.id") (f "c.hhead"))),
  check "witness_late" "The witness ends after this job; give an earlier place."
    (le (f "a.hend") e),
  check "witness_early" "A later running job also ends no later; give the last such job."
    (.lt e (f "an.hend"))]

/-- Bindings of a start: the witness and the running job after it. -/
def witnessBindings : List Binding := [input "a" "job" "witness", via "an" "a" "hnext"]

/-- Start queued job `x`, linked between `xp` and `xn` in the queue, after the witness. -/
def startQueued (x xp xn : String) : List KernelApp.Effect := [
  .update xp [("qnext", f (xn ++ ".id"))],
  .update xn [("qprev", f (xp ++ ".id"))],
  .update "a" [("hnext", f (x ++ ".id"))],
  .update "an" [("hprev", f (x ++ ".id"))],
  .update x [("state", s "running"), ("hprev", f "a.id"), ("hnext", f "an.id"),
    ("hend", endOf x), ("started_at", f "c.clock")]]

/-! ## Setting up a cluster -/

def sentinel (hend : Option Int := none) : List (String × Expr) :=
  [("state", s "sentinel")] ++ (match hend with | some e => [("hend", n e)] | none => [])

def createCluster : Command where
  name := "create_cluster"
  params := [{ name := "total", kind := .int }]
  checks := [check "no_processors" "A cluster has at least one processor." (.lt (n 0) (f "input.total"))]
  effects := [
    .create "qh" "job" (sentinel), .create "qt" "job" (sentinel),
    .create "hh" "job" (sentinel (some (-1))), .create "ht" "job" (sentinel (some farEnd)),
    .create "c" "cluster" [("total", f "input.total"), ("free", f "input.total"), ("clock", n 0),
      ("phase", s "idle"), ("after_walk", s "idle"), ("ended", ff), ("has_prio", ff),
      ("qhead", f "qh.id"), ("qtail", f "qt.id"), ("hhead", f "hh.id"), ("htail", f "ht.id"),
      ("started", n 0), ("finished", n 0)]]

def linkSentinels : Command where
  name := "link_sentinels"
  params := [clusterParam]
  bindings := [theCluster, via "qh" "c" "qhead", via "qt" "c" "qtail", via "hh" "c" "hhead",
    via "ht" "c" "htail"]
  checks := [check "already_linked" "The cluster's lists are already linked."
    (.not (.isSet (f "qh.qnext")))]
  effects := [
    .update "qh" [("qnext", f "qt.id"), ("cluster", f "c.id")],
    .update "qt" [("qprev", f "qh.id"), ("cluster", f "c.id")],
    .update "hh" [("hnext", f "ht.id"), ("cluster", f "c.id")],
    .update "ht" [("hprev", f "hh.id"), ("cluster", f "c.id")]]

/-! ## A scheduler call: its time and the jobs that ended -/

def beginChecks : List Check := [
  inPhase "idle",
  check "not_settled" "Settle the jobs that ended before the next call." (.not (f "c.ended")),
  check "time_backwards" "A call cannot be earlier than the last one." (le (f "c.clock") (f "input.at"))]

def beginCall (clears : Bool) : Command where
  name := "begin_call"
  params := [clusterParam, { name := "at", kind := .int }]
  bindings := [theCluster]
  checks := beginChecks
  effects := [.update "c" ([("clock", f "input.at")] ++ (if clears then [("has_prio", ff)] else []))]

/-- A running job ended: its processors are free again and it leaves the running list. -/
def endJob : Command where
  name := "end_job"
  params := [clusterParam, { name := "job", kind := .uuid, reference := some "job" }]
  bindings := [theCluster, input "x" "job" "job", via "hp" "x" "hprev", via "hn" "x" "hnext"]
  checks := [inPhase "idle", ownedBy "x", isState "x" "running" "not_running",
    check "no_size" "The job has no positive processor count." (.lt (n 0) (f "x.procs")),
    check "overfreed" "More processors would be free than the cluster has."
      (le (.add (f "c.free") (f "x.procs")) (f "c.total"))]
  effects := [
    .update "hp" [("hnext", f "hn.id")],
    .update "hn" [("hprev", f "hp.id")],
    .update "x" [("state", s "done"), ("ended_at", f "c.clock")],
    .update "c" [("free", .add (f "c.free") (f "x.procs")), ("ended", tt),
      ("finished", .add (f "c.finished") (n 1))]]

/-! ## Decisions both policies share -/

/-- The queue is empty: its head sentinel points at its tail sentinel. -/
def queueEmpty : Expr := .eq (f "qh.qnext") (f "c.qtail")

/-- Job `x` asks for no more processors than are free. -/
def fitsNow (x : String) : Expr := le (f (x ++ ".procs")) (f "c.free")

/-- Job `x` would not delay the head's reservation: it ends by it, or it fits in the
processors spare at it. -/
def spares (x : String) : Expr :=
  .or (le (endOf x) (f "c.exp")) (le (f (x ++ ".procs")) (f "c.rem"))

/-- Job `x` may be backfilled now. -/
def backfills (x : String) : Expr := .and (fitsNow x) (spares x)

/-- It ends after the reservation, so it uses spare processors there. -/
def crosses (x : String) : Expr := .lt (f "c.exp") (endOf x)

def startCluster (x : String) (extra : List (String × Expr)) : KernelApp.Effect :=
  .update "c" ([("free", .sub (f "c.free") (f (x ++ ".procs"))),
    ("started", .add (f "c.started") (n 1))] ++ extra)

def drainBindings : List Binding := [theCluster, via "qh" "c" "qhead", via "x" "qh" "qnext"]

/-- Start the oldest waiting job: it fits now. -/
def drainStart (extra : List (String × Expr)) : Command where
  name := "drain_start"
  params := [clusterParam, witnessParam]
  bindings := drainBindings ++ [via "xn" "x" "qnext"] ++ witnessBindings
  checks := [inPhase "drain", isState "x" "queued" "queue_empty",
    check "too_big" "The oldest waiting job needs more processors than are free." (fitsNow "x")] ++
    witnessed (endOf "x")
  effects := startQueued "x" "qh" "xn" ++ [startCluster "x" extra]

def drainEmpty (extra : List (String × Expr)) : Command where
  name := "drain_empty"
  params := [clusterParam]
  bindings := drainBindings
  checks := [inPhase "drain", isState "x" "sentinel" "queue_not_empty"]
  effects := [.update "c" ([("phase", s "idle")] ++ extra)]

def drainBlockBindings : List Binding := drainBindings ++ [via "hh" "c" "hhead"]

def drainBlockChecks : List Check := [inPhase "drain", isState "x" "queued" "queue_empty",
  check "fits" "The oldest waiting job fits now: start it." (.not (fitsNow "x"))]

/-! ## Submitting a job -/

def submitParams (witness : Bool) : List Param :=
  [clusterParam, { name := "name", kind := .str }, { name := "procs", kind := .int },
   { name := "walltime", kind := .int }] ++ (if witness then [witnessParam] else [])

def jobFields : List (String × Expr) := [("cluster", f "c.id"), ("name", f "input.name"),
  ("procs", f "input.procs"), ("walltime", f "input.walltime"), ("submitted", f "c.clock")]

def submitChecks : List Check := [inPhase "idle",
  check "not_settled" "Settle the jobs that ended first." (.not (f "c.ended")),
  check "bad_size" "A job asks for one processor to the whole cluster."
    (.and (.lt (n 0) (f "input.procs")) (le (f "input.procs") (f "c.total"))),
  check "bad_walltime" "A job's walltime is positive." (.lt (n 0) (f "input.walltime"))]

/-- The new job's end if it starts now. -/
def newEnd : Expr := .add (f "c.clock") (f "input.walltime")
def newFits : Expr := le (f "input.procs") (f "c.free")
def newSpares : Expr := .or (le newEnd (f "c.exp")) (le (f "input.procs") (f "c.rem"))

def submitStart (allowed : Expr) (extra : List (String × Expr)) : Command where
  name := "submit_start"
  params := submitParams true
  bindings := [theCluster] ++ witnessBindings
  checks := submitChecks ++ [check "must_wait" "This job may not start now." allowed] ++
    witnessed newEnd
  effects := [
    .create "j" "job" (jobFields ++ [("state", s "running"), ("hprev", f "a.id"),
      ("hnext", f "an.id"), ("hend", newEnd), ("started_at", f "c.clock")]),
    .update "a" [("hnext", f "j.id")],
    .update "an" [("hprev", f "j.id")],
    .update "c" ([("free", .sub (f "c.free") (f "input.procs")),
      ("started", .add (f "c.started") (n 1))] ++ extra)]

def appendBindings : List Binding :=
  [theCluster, via "qh" "c" "qhead", via "t" "c" "qtail", via "tp" "t" "qprev"]

def appendEffects : List KernelApp.Effect := [
  .create "j" "job" (jobFields ++ [("state", s "queued"), ("qprev", f "tp.id"), ("qnext", f "t.id")]),
  .update "tp" [("qnext", f "j.id")],
  .update "t" [("qprev", f "j.id")]]

def submitQueue (waits : List Check) : Command where
  name := "submit_queue"
  params := submitParams false
  bindings := appendBindings
  checks := submitChecks ++ waits
  effects := appendEffects


def submitPrio (guards : List Check) (extra : List (String × Expr)) : Command where
  name := "submit_prio"
  params := submitParams false
  bindings := appendBindings ++ [via "hh" "c" "hhead"]
  checks := submitChecks ++ guards
  effects := appendEffects ++ [.update "c" extra]

/-! ## Computing the head's reservation: a walk along the running list

`need` is the head's processor count and `acc` what the running jobs walked so far free.
The reservation is the end of the first running job at which the free processors and
those released reach `need`; `rem` is what is spare then. -/

def walkBindings : List Binding := [theCluster, via "h" "c" "cursor"]

def reached : Expr := le (f "c.need") (.add (.add (f "c.free") (f "c.acc")) (f "h.procs"))

def walkFound : Command where
  name := "walk_found"
  params := [clusterParam]
  bindings := walkBindings ++ [via "qh" "c" "qhead", via "p" "qh" "qnext"]
  checks := [inPhase "walk", isState "h" "running" "walked_off",
    check "not_reached" "Not enough processors yet: walk on." reached]
  effects := [.update "c" [("exp", f "h.hend"),
    ("rem", .sub (.add (.add (f "c.free") (f "c.acc")) (f "h.procs")) (f "c.need")),
    ("acc", n 0),
    ("phase", .ite (.eq (f "c.after_walk") (s "backfill")) (s "backfill") (s "idle")),
    ("cursor", .ite (.eq (f "c.after_walk") (s "backfill")) (f "p.qnext") (f "c.cursor"))]]

def walkNext : Command where
  name := "walk_next"
  params := [clusterParam]
  bindings := walkBindings
  checks := [inPhase "walk", isState "h" "running" "walked_off",
    check "reached" "Enough processors here: the reservation is this job's end." (.not reached)]
  effects := [.update "c" [("acc", .add (f "c.acc") (f "h.procs")), ("cursor", f "h.hnext")]]

/-! ## Backfilling: one waiting job after the head at a time -/

def bfBindings : List Binding := [theCluster, via "y" "c" "cursor"]

/-- There is a job to look at and a free processor. -/
def bfLive : Expr := .and (.eq (f "y.state") (s "queued")) (.lt (n 0) (f "c.free"))

def backfillDone : Command where
  name := "backfill_done"
  params := [clusterParam]
  bindings := bfBindings
  checks := [inPhase "backfill", check "more_to_try" "A waiting job remains and a processor is free." (.not bfLive)]
  effects := [.update "c" [("phase", s "idle")]]

/-- Start the job at the cursor: it may be backfilled (`guard`). -/
def backfillStartWith (guard : Expr) : Command where
  name := "backfill_start"
  params := [clusterParam, witnessParam]
  bindings := bfBindings ++ [via "yp" "y" "qprev", via "yn" "y" "qnext"] ++ witnessBindings
  checks := [inPhase "backfill", check "nothing_to_try" "No waiting job is left, or no processor is free." bfLive,
    check "would_delay" "This job would delay the head's reservation, or does not fit now." guard] ++
    witnessed (endOf "y")
  effects := startQueued "y" "yp" "yn" ++ [startCluster "y" [
    ("rem", .ite (crosses "y") (.sub (f "c.rem") (f "y.procs")) (f "c.rem")),
    ("cursor", f "yn.id")]]

/-- Pass over the job at the cursor: it may not be backfilled. -/
def backfillSkipWith (guard : Expr) : Command where
  name := "backfill_skip"
  params := [clusterParam]
  bindings := bfBindings
  checks := [inPhase "backfill", check "nothing_to_try" "No waiting job is left, or no processor is free." bfLive,
    check "backfills" "This job can be backfilled: start it." (.not guard)]
  effects := [.update "c" [("cursor", f "y.qnext")]]

def backfillStart : Command := backfillStartWith (backfills "y")
def backfillSkip : Command := backfillSkipWith (backfills "y")

/-! ## FCFS (batsched `fcfs`) -/

namespace Fcfs

/-- After jobs end, start waiting jobs from the oldest while they fit. -/
def settle : Command where
  name := "settle"
  params := [clusterParam]
  bindings := [theCluster, via "qh" "c" "qhead"]
  checks := [inPhase "idle"]
  effects := [.update "c" [("phase", .ite (f "c.ended") (s "drain") (s "idle")), ("ended", ff)]]

def drainBlock : Command where
  name := "drain_block"
  params := [clusterParam]
  bindings := drainBlockBindings
  checks := drainBlockChecks
  effects := [.update "c" [("phase", s "idle")]]

/-- A new job starts only if nobody waits and it fits. -/
def startsNow : Expr := .and queueEmpty newFits

def commands : List Command := [
  createCluster, linkSentinels, beginCall true, endJob, settle,
  drainStart [], drainEmpty [], drainBlock, walkFound, walkNext,
  backfillDone, backfillStart, backfillSkip,
  { submitStart startsNow [] with bindings := [theCluster, via "qh" "c" "qhead"] ++ witnessBindings },
  submitQueue [check "may_start" "This job may start now." (.not startsNow)],
  submitPrio [check "no_reservations" "First come, first served keeps no reservation." ff] []]

end Fcfs

/-! ## EASY backfilling (batsched `easy_bf_fast`) -/

namespace Easy

def hasPrio : Expr := f "c.has_prio"

/-- After jobs end with a head waiting, or with a queue and no head (after a switch from
another policy): start from the oldest while they fit, then reserve for the head. -/
def settle : Command where
  name := "settle"
  params := [clusterParam]
  bindings := [theCluster, via "qh" "c" "qhead"]
  checks := [inPhase "idle"]
  effects := [.update "c" [
    ("phase", .ite (.or (.and (f "c.ended") hasPrio) (.and (.not hasPrio) (.not queueEmpty)))
      (s "drain") (s "idle")),
    ("ended", ff)]]

/-- The oldest waiting job does not fit: it is the head. Reserve for it, then backfill if a
processor is free. A head that was already reserved and no free processor: nothing to do. -/
def drainBlock : Command where
  name := "drain_block"
  params := [clusterParam]
  bindings := drainBlockBindings
  checks := drainBlockChecks
  effects := [.update "c" [
    ("phase", .ite (.and hasPrio (le (f "c.free") (n 0))) (s "idle") (s "walk")),
    ("after_walk", .ite (.lt (n 0) (f "c.free")) (s "backfill") (s "idle")),
    ("has_prio", tt), ("cursor", f "hh.hnext"), ("acc", n 0), ("need", f "x.procs")]]

/-- It ends after the reservation: it uses spare processors there. -/
def newCrosses : Expr := .and hasPrio (.lt (f "c.exp") newEnd)

/-- A new job may start now: it fits and, when a head waits, `admits` it. -/
def startsWhen (admits : Expr) : Expr := .and newFits (.or (.not hasPrio) admits)

/-- The commands of an EASY policy whose backfills admit `guard` (for the job at the
cursor, `y`) and new jobs admit `admits` while a head waits. -/
def submitStartWith (admits : Expr) : Command :=
  { submitStart (startsWhen admits) [("rem", .ite newCrosses (.sub (f "c.rem") (f "input.procs")) (f "c.rem"))] with
    bindings := [theCluster, via "qh" "c" "qhead"] ++ witnessBindings
    checks := submitChecks ++ [check "unsettled_queue" "Jobs wait with no head: settle first." (.or hasPrio queueEmpty),
      check "must_wait" "This job may not start now." (startsWhen admits)] ++ witnessed newEnd }

def commandsWith (guard admits : Expr) : List Command := [
  createCluster, linkSentinels, beginCall false, endJob, settle,
  drainStart [("has_prio", ff)], drainEmpty [("has_prio", ff)], drainBlock, walkFound, walkNext,
  backfillDone, backfillStartWith guard, backfillSkipWith guard,
  submitStartWith admits,
  submitQueue [check "no_head" "No head job waits: this job starts or becomes the head." hasPrio,
    check "may_start" "This job may start now." (.not (startsWhen admits))],
  submitPrio [check "has_head" "A head job already waits." (.not hasPrio),
      check "fits" "The job fits now." (.not newFits),
      check "queue_not_empty" "Jobs already wait." queueEmpty,
      check "may_start" "This job may start now." (.not (startsWhen admits))]
    [("has_prio", tt), ("phase", s "walk"), ("after_walk", s "idle"), ("need", f "input.procs"),
     ("acc", n 0), ("cursor", f "hh.hnext")]]

/-- EASY as batsched's `easy_bf_fast`: backfill what fits and does not delay the head. -/
def submitStartE : Command := submitStartWith newSpares
def commands : List Command := commandsWith (backfills "y") newSpares

/-! ### Candidate variants (offline replay, step 7 of the benchmark)

Two published refinements of EASY's backfill rule, each one more condition: -/

/-- Backfill only jobs that end by the head's reservation; never use its spare processors. -/
def noSpareCommands : List Command :=
  commandsWith (.and (backfills "y") (le (endOf "y") (f "c.exp")))
    (.and newSpares (le newEnd (f "c.exp")))

/-- The two-hour walltime, in microseconds. -/
def shortWalltime : Int := 7200000000

/-- Backfill only jobs of at most two hours' walltime. -/
def shortCommands : List Command :=
  commandsWith (.and (backfills "y") (le (f "y.walltime") (n shortWalltime)))
    (.and newSpares (le (f "input.walltime") (n shortWalltime)))

end Easy

def types : List RecordType := [cluster, job]

def fcfs : App where
  name := "batsim_sched"
  version := 1
  types := types
  commands := Fcfs.commands

def easy : App where
  name := "batsim_sched"
  version := 2
  types := types
  commands := Easy.commands

/-- Every version keeps the records as they are: switching policy changes no data. -/
def unchanged : Migration := {}

/-- Candidates are versions 3 and 4 of the same app, for the offline replay. -/
def easyNoSpare : App := { easy with version := 3, commands := Easy.noSpareCommands }
def easyShort : App := { easy with version := 4, commands := Easy.shortCommands }


/-! ## What is proved, and what is not

All of these are theorems about the app's Lean model: the commands' checks and effects
evaluated by `Expr.eval` and `firstFailure`, the semantics `Command.run` gives them. They
say nothing about the kernel's Python runtime, PostgreSQL, the harness or Batsim, which
the benchmark checks against the whole recorded history instead (its rule checks and record audit).

1. `steps_exclusive_*`, `submits_exclusive_*` (all four versions): in any one environment at
   most one step command, and at most one submit command, passes its checks. Commands of
   one phase bind the job they look at the same way (`x`, `h` or `y`), which is what makes
   one shared environment the right one; that is read off the commands, not proved. It
   says "at most one", not that one always passes.
2. `free_never_negative_*`: every write of a cluster's free processor count, by every
   command of v1 and v2, is never a negative integer when the count the command read was
   not one. `free_preserved_*` (end of the file, all four versions) lifts this to every
   reachable state: the platform's own `Promise.Preserved`, over `Command.run`, from any
   store in which no cluster has a negative count. Each installed version declares it as
   its promise. That the counter equals the processors not in use is not proved; the
   recorded history is checked for it (the benchmark's rule checks and record audit).
3. `spare_never_negative` (v2): every write of the spare counter at the head's reservation
   is never a negative integer when the counter read was not one: a job backfilled past
   the reservation is always taken from what the counter says is spare. That the counter
   equals the real spare (which needs the running list sorted and the reservation fresh)
   is not proved.
4. `backfill_guard` (v2): `backfill_start` runs only when the job fits now and ends by the
   head's reservation or fits in the spare; `submit_start` only when the new job fits and,
   if a head waits, the same holds.

Not proved: that no job starves. EASY's argument for it needs the reservation to be a
bound on the head's start, which holds only when every running job ends by its walltime
and the reservation was computed over the sorted running list; neither is a statement
about one command. The benchmark checks instead, on every history, that every job
started and that each head started no later than its first reservation, give or take
Batsim's message latency (the benchmark's rule checks). -/

namespace Proofs

theorem holds_of_none {env : Record} : ∀ {cs : List Check}, firstFailure env cs = none →
    ∀ c ∈ cs, (c.holds.eval env).truthy = true
  | [], _, _, h => nomatch h
  | d :: rest, ok, c, mem => by
    simp only [firstFailure] at ok
    split at ok
    · rename_i hd
      rcases List.mem_cons.1 mem with rfl | m
      · exact hd
      · exact holds_of_none ok c m
    · cases ok

/-! ### 1. At most one step -/

def strEq : Expr → Option (String × String)
  | .eq (.field x) (.lit (.str u)) => some (x, u)
  | _ => none

/-- Two conditions that cannot both hold: one is the other negated, one is false, or both
say one field equals two different strings. -/
def clash (a b : Expr) : Bool :=
  b == .not a || a == .not b || a == .lit (.bool false) || b == .lit (.bool false) ||
    match strEq a, strEq b with
    | some (x, u), some (y, v) => x == y && u != v
    | _, _ => false

theorem not_both (env : Record) (a : Expr) :
    ¬ ((a.eval env).truthy = true ∧ ((Expr.not a).eval env).truthy = true) := by
  intro ⟨h, k⟩
  simp only [Expr.eval, Value.truthy_bool, h, Bool.not_true, Bool.false_eq_true] at k

theorem eqStr_truthy {v : Value} {u : String} (h : (eqV v (.str u)).truthy = true) : v = .str u := by
  cases v <;> simp_all [eqV]

theorem strEq_sound {a : Expr} {x u : String} (h : strEq a = some (x, u)) (env : Record)
    (t : (a.eval env).truthy = true) : env.get x = .str u := by
  unfold strEq at h
  split at h
  · cases h
    exact eqStr_truthy (by simpa [Expr.eval] using t)
  · cases h

theorem clash_sound {a b : Expr} (h : clash a b = true) (env : Record) :
    ¬ ((a.eval env).truthy = true ∧ (b.eval env).truthy = true) := by
  intro ⟨ta, tb⟩
  unfold clash at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((rfl | rfl) | rfl) | rfl) | h
  · exact not_both env a ⟨ta, tb⟩
  · exact not_both env b ⟨tb, ta⟩
  · simp [Expr.eval, Value.truthy] at ta
  · simp [Expr.eval, Value.truthy] at tb
  · split at h
    · rename_i x u y v ha hb
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
      obtain ⟨rfl, ne⟩ := h
      have := (strEq_sound ha env ta).symm.trans (strEq_sound hb env tb)
      exact ne (by cases this; rfl)
    · cases h

/-- Some check of `c` clashes with some check of `d`. -/
def apart (c d : Command) : Bool :=
  c.checks.any fun x => d.checks.any fun y => clash x.holds y.holds

theorem apart_sound {c d : Command} (h : apart c d = true) (env : Record) :
    ¬ (firstFailure env c.checks = none ∧ firstFailure env d.checks = none) := by
  intro ⟨pc, pd⟩
  simp only [apart, List.any_eq_true] at h
  obtain ⟨x, mx, y, my, cl⟩ := h
  exact clash_sound cl env ⟨holds_of_none pc x mx, holds_of_none pd y my⟩

def pairwiseApart : List Command → Bool
  | [] => true
  | c :: rest => rest.all (apart c) && pairwiseApart rest

def passes (env : Record) (c : Command) : Bool := (firstFailure env c.checks).isNone

theorem at_most_one : ∀ {cs : List Command}, pairwiseApart cs = true → ∀ env,
    (cs.filter (passes env)).length ≤ 1
  | [], _, _ => by simp
  | c :: rest, h, env => by
    simp only [pairwiseApart, Bool.and_eq_true, List.all_eq_true] at h
    have tail := at_most_one h.2 env
    by_cases pc : passes env c = true
    · have none : rest.filter (passes env) = [] := by
        rw [List.filter_eq_nil_iff]
        intro d md pd
        simp only [passes, Option.isNone_iff_eq_none] at pc pd
        exact apart_sound (h.1 d md) env ⟨pc, pd⟩
      simp [pc, none]
    · simp only [List.filter_cons, pc]
      simpa using tail

def named (names : List String) (app : App) : List Command :=
  app.commands.filter fun c => names.contains c.name

def stepNames : List String := ["drain_start", "drain_empty", "drain_block", "walk_found",
  "walk_next", "backfill_done", "backfill_start", "backfill_skip"]

def submitNames : List String := ["submit_start", "submit_queue", "submit_prio"]

theorem steps_exclusive_fcfs (env : Record) : ((named stepNames fcfs).filter (passes env)).length ≤ 1 :=
  at_most_one (by decide +kernel) env

theorem steps_exclusive_easy (env : Record) : ((named stepNames easy).filter (passes env)).length ≤ 1 :=
  at_most_one (by decide +kernel) env

theorem submits_exclusive_fcfs (env : Record) : ((named submitNames fcfs).filter (passes env)).length ≤ 1 :=
  at_most_one (by decide +kernel) env

theorem submits_exclusive_easy (env : Record) : ((named submitNames easy).filter (passes env)).length ≤ 1 :=
  at_most_one (by decide +kernel) env

theorem steps_exclusive_nospare (env : Record) :
    ((named stepNames easyNoSpare).filter (passes env)).length ≤ 1 :=
  at_most_one (by decide +kernel) env

theorem steps_exclusive_short (env : Record) :
    ((named stepNames easyShort).filter (passes env)).length ≤ 1 :=
  at_most_one (by decide +kernel) env

theorem submits_exclusive_nospare (env : Record) :
    ((named submitNames easyNoSpare).filter (passes env)).length ≤ 1 :=
  at_most_one (by decide +kernel) env

theorem submits_exclusive_short (env : Record) :
    ((named submitNames easyShort).filter (passes env)).length ≤ 1 :=
  at_most_one (by decide +kernel) env

/-- The lists name every step and submit command, so none is left out of the theorems. -/
theorem steps_named : (named stepNames fcfs).length = 8 ∧ (named stepNames easy).length = 8 ∧
    (named submitNames fcfs).length = 3 ∧ (named submitNames easy).length = 3 := by decide +kernel



/-! ### 2 and 3. Free processors and the head's spare are never negative -/

/-- Not a negative integer. -/
def notNegative : Value → Prop
  | .int k => 0 ≤ k
  | _ => True

/-- What a command writes to `field` of the record it names `alias`. -/
def pick (field : String) (fs : List (String × Expr)) : List Expr :=
  fs.filterMap fun p => if p.1 == field then some p.2 else none

def writesOf (alias field : String) (c : Command) : List Expr :=
  c.effects.flatMap fun
    | .update a fs => if a == alias then pick field fs else []
    | .create a _ fs => if a == alias then pick field fs else []
    | _ => []

theorem truthy_or (x y : Value) : (orV x y).truthy = (x.truthy || y.truthy) := by
  simp [orV]

theorem truthy_and (x y : Value) : (andV x y).truthy = (x.truthy && y.truthy) := by
  simp [andV]

theorem lt_ints {x y : Value} (h : (ltV x y).truthy = true) : ∃ a b, x = .int a ∧ y = .int b ∧ a < b := by
  cases x <;> cases y <;> simp_all [ltV]

theorem eq_int {x : Value} {k : Int} (h : (eqV x (.int k)).truthy = true) : x = .int k := by
  cases x <;> simp_all [eqV]

/-- `le a b` holds with `b` an integer: `a` is an integer no greater. -/
theorem le_int {env : Record} {a b : Expr} {k : Int} (hb : b.eval env = .int k)
    (t : ((le a b).eval env).truthy = true) : ∃ j, a.eval env = .int j ∧ j ≤ k := by
  simp only [le, Expr.eval, truthy_or, Bool.or_eq_true, hb] at t
  rcases t with t | t
  · obtain ⟨j, k', ha, hk, lt⟩ := lt_ints t
    cases hk
    exact ⟨j, ha, Int.le_of_lt lt⟩
  · exact ⟨k, eq_int t, Int.le_refl k⟩

/-- `le a b` fails when both are integers and `b < a`. -/
theorem le_false {env : Record} {a b : Expr} {i j : Int} (ha : a.eval env = .int i)
    (hb : b.eval env = .int j) (lt : j < i) : ((le a b).eval env).truthy = false := by
  simp only [le, Expr.eval, truthy_or, ha, hb, ltV, eqV, Value.truthy_bool, Bool.or_eq_false_iff,
    decide_eq_false_iff_not, Value.int.injEq]
  omega

theorem lt_zero {env : Record} {p : Expr} (t : ((Expr.lt (.lit (.int 0)) p).eval env).truthy = true) :
    ∃ j, p.eval env = .int j ∧ 0 < j := by
  obtain ⟨a, b, ha, hb, lt⟩ := lt_ints (by simpa [Expr.eval] using t)
  cases ha
  exact ⟨b, hb, lt⟩

/-- The conjuncts of a condition. -/
def conj : Expr → List Expr
  | .and a b => conj a ++ conj b
  | e => [e]

theorem conj_holds {env : Record} : ∀ {e : Expr}, (e.eval env).truthy = true → ∀ x ∈ conj e,
    (x.eval env).truthy = true
  | .and a b, t, x, m => by
    simp only [Expr.eval, truthy_and, Bool.and_eq_true] at t
    simp only [conj, List.mem_append] at m
    rcases m with m | m
    · exact conj_holds t.1 x m
    · exact conj_holds t.2 x m
  | .lit _, t, x, m | .field _, t, x, m | .eq _ _, t, x, m | .lt _ _, t, x, m | .add _ _, t, x, m
  | .sub _ _, t, x, m | .mul _ _, t, x, m | .div _ _, t, x, m | .mod _ _, t, x, m
  | .min _ _, t, x, m | .max _ _, t, x, m | .not _, t, x, m | .or _ _, t, x, m
  | .ite _ _ _, t, x, m | .isSet _, t, x, m => by
    simp only [conj, List.mem_singleton] at m
    subst m; exact t

/-- Some check states `e`, alone or as one of its conjuncts. -/
def states (checks : List Check) (e : Expr) : Bool := checks.any fun c => (conj c.holds).contains e

theorem stated {env : Record} {checks : List Check} {e : Expr}
    (ok : ∀ c ∈ checks, (c.holds.eval env).truthy = true) (h : checks.any (·.holds == e) = true) :
    (e.eval env).truthy = true := by
  obtain ⟨c, m, q⟩ := List.any_eq_true.1 h
  rw [← beq_iff_eq.1 q]
  exact ok c m

def freeF : Expr := .field "c.free"
def remF : Expr := .field "c.rem"

/-- The forms a write of `free` takes, each with the check that makes it safe. -/
def safeFree (checks : List Check) : Expr → Bool
  | .sub x p => x == freeF && states checks (le p freeF)
  | .add x p => x == freeF && states checks (.lt (.lit (.int 0)) p)
  | .field n => n == "input.total" && states checks (.lt (.lit (.int 0)) (.field "input.total"))
  | _ => false

theorem held {env : Record} {checks : List Check} {e : Expr}
    (ok : ∀ c ∈ checks, (c.holds.eval env).truthy = true) (h : states checks e = true) :
    (e.eval env).truthy = true := by
  obtain ⟨c, m, q⟩ := List.any_eq_true.1 h
  exact conj_holds (ok c m) e (List.elem_iff.1 q)

theorem safeFree_sound {checks : List Check} {e : Expr} (h : safeFree checks e = true) {env : Record}
    (ok : ∀ c ∈ checks, (c.holds.eval env).truthy = true)
    (pre : notNegative (env.get "c.free")) : notNegative (e.eval env) := by
  cases e with
  | sub x p =>
    simp only [safeFree, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, c⟩ := h
    have t := held ok c
    simp only [Expr.eval, freeF]
    cases hf : env.get "c.free" with
    | int k =>
      obtain ⟨j, hp, le⟩ := le_int (a := p) (b := freeF) (k := k) (by simp only [freeF, Expr.eval]; exact hf) t
      rw [hp]; simp only [subV, notNegative]; rw [hf] at pre; simp only [notNegative] at pre; omega
    | none | bool | str => simp [subV, notNegative]
  | add x p =>
    simp only [safeFree, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, c⟩ := h
    obtain ⟨j, hp, pos⟩ := lt_zero (held ok c)
    simp only [Expr.eval, freeF, hp]
    cases hf : env.get "c.free" with
    | int k => simp only [addV, notNegative]; rw [hf] at pre; simp only [notNegative] at pre; omega
    | none | bool | str => simp [addV, notNegative]
  | field n =>
    simp only [safeFree, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, c⟩ := h
    obtain ⟨j, hp, pos⟩ := lt_zero (held ok c)
    rw [hp]; simp only [notNegative]; omega
  | _ => simp [safeFree] at h

/-- Every command writes `field` of the cluster only in a form `safe` accepts. -/
def SafeWrites (safe : List Check → Expr → Bool) (field : String) (app : App) : Bool :=
  app.commands.all fun c => (writesOf "c" field c).all (safe c.checks)

theorem never_negative {safe : List Check → Expr → Bool} {field : String}
    (sound : ∀ {checks e}, safe checks e = true → ∀ {env : Record},
      (∀ c ∈ checks, (c.holds.eval env).truthy = true) → notNegative (env.get ("c." ++ field)) →
      notNegative (e.eval env))
    {app : App} (all : SafeWrites safe field app = true) :
    ∀ c ∈ app.commands, ∀ env, firstFailure env c.checks = none →
      notNegative (env.get ("c." ++ field)) →
      ∀ e ∈ writesOf "c" field c, notNegative (e.eval env) := by
  intro c mc env ok pre e me
  have hc := List.all_eq_true.1 all c mc
  exact sound (List.all_eq_true.1 hc e me) (holds_of_none ok) pre

theorem free_safe_fcfs : SafeWrites safeFree "free" fcfs = true := by decide +kernel

theorem free_safe_easy : SafeWrites safeFree "free" easy = true := by decide +kernel

/-- **The free counter never goes negative (FCFS).** In the environment a command's checks
read, when they all hold and the free count read is not negative, no value the command
writes to it is. -/
theorem free_never_negative_fcfs : ∀ c ∈ fcfs.commands, ∀ env, firstFailure env c.checks = none →
    notNegative (env.get "c.free") → ∀ e ∈ writesOf "c" "free" c, notNegative (e.eval env) :=
  never_negative (safe := safeFree) safeFree_sound free_safe_fcfs

theorem free_never_negative_easy : ∀ c ∈ easy.commands, ∀ env, firstFailure env c.checks = none →
    notNegative (env.get "c.free") → ∀ e ∈ writesOf "c" "free" c, notNegative (e.eval env) :=
  never_negative (safe := safeFree) safeFree_sound free_safe_easy


/-- The forms a write of the head's spare takes, each with the check that makes it safe:
a recomputed spare (what is free and released minus what the head needs, checked to be
enough), and a backfill that ends after the reservation taking its processors from the
spare (checked to fit in it). -/
def safeRem (checks : List Check) : Expr → Bool
  | .sub x y => states checks (le y x)
  | .ite (.lt ex en) (.sub r p) r' =>
    r == remF && r' == remF && states checks (.or (le en ex) (le p remF))
  | .ite (.and h (.lt ex en)) (.sub r p) r' =>
    r == remF && r' == remF && states checks (.or (.not h) (.or (le en ex) (le p remF)))
  | _ => false

/-- Taking `p` from the spare when `le p remF` holds leaves it not negative. -/
theorem take_spare {env : Record} {p : Expr} (t : ((le p remF).eval env).truthy = true) :
    notNegative ((Expr.sub remF p).eval env) := by
  simp only [Expr.eval]
  cases hr : env.get "c.rem" with
  | int r =>
    obtain ⟨j, hp, le⟩ := le_int (a := p) (b := remF) (k := r) (by simp only [remF, Expr.eval]; exact hr) t
    simp only [remF, Expr.eval] at hr ⊢
    rw [hr, hp]; simp only [subV, notNegative]; omega
  | none | bool | str =>
    simp only [remF, Expr.eval] at hr ⊢
    rw [hr]; cases p.eval env <;> simp [subV, notNegative]

/-- After the reservation `ex < en`, a job ending at `en` must fit in the spare. -/
theorem crossing {env : Record} {ex en p : Expr}
    (lt : ((Expr.lt ex en).eval env).truthy = true)
    (t : ((Expr.or (le en ex) (le p remF)).eval env).truthy = true) :
    ((le p remF).eval env).truthy = true := by
  obtain ⟨a, b, ha, hb, ab⟩ := lt_ints (by simpa [Expr.eval] using lt)
  have no := le_false (a := en) (b := ex) hb ha ab
  simpa [Expr.eval, truthy_or, no] using t

theorem safeRem_sound {checks : List Check} {e : Expr} (h : safeRem checks e = true) {env : Record}
    (ok : ∀ c ∈ checks, (c.holds.eval env).truthy = true)
    (pre : notNegative (env.get "c.rem")) : notNegative (e.eval env) := by
  unfold safeRem at h
  split at h
  · rename_i x y
    have t := held ok h
    simp only [Expr.eval]
    cases hx : x.eval env with
    | int k =>
      obtain ⟨j, hy, le⟩ := le_int (a := y) (b := x) (k := k) hx t
      rw [hy]; simp only [subV, notNegative]; omega
    | none | bool | str => cases y.eval env <;> simp [subV, notNegative]
  · rename_i ex en r p r'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, c⟩ := h
    by_cases cond : ((Expr.lt ex en).eval env).truthy = true
    · have v : (Expr.ite (.lt ex en) (.sub remF p) remF).eval env = (Expr.sub remF p).eval env := by
        simp only [Expr.eval] at cond ⊢; simp [cond]
      rw [v]; exact take_spare (crossing cond (held ok c))
    · have v : (Expr.ite (.lt ex en) (.sub remF p) remF).eval env = remF.eval env := by
        simp only [Expr.eval] at cond ⊢; simp [cond]
      rw [v]; simpa [remF, Expr.eval] using pre
  · rename_i hh ex en r p r'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, c⟩ := h
    by_cases cond : ((Expr.and hh (.lt ex en)).eval env).truthy = true
    · have v : (Expr.ite (.and hh (.lt ex en)) (.sub remF p) remF).eval env =
          (Expr.sub remF p).eval env := by
        simp only [Expr.eval] at cond ⊢; simp [cond]
      rw [v]
      simp only [Expr.eval, truthy_and, Bool.and_eq_true] at cond
      have t := held ok c
      simp only [Expr.eval, truthy_or, cond.1, Value.truthy_bool, Bool.not_true, Bool.false_or] at t
      exact take_spare (crossing (by simpa [Expr.eval] using cond.2) (by simpa [Expr.eval, truthy_or] using t))
    · have v : (Expr.ite (.and hh (.lt ex en)) (.sub remF p) remF).eval env = remF.eval env := by
        simp only [Expr.eval] at cond ⊢; simp [cond]
      rw [v]; simpa [remF, Expr.eval] using pre
  · cases h

theorem spare_safe_easy : SafeWrites safeRem "rem" easy = true := by decide +kernel

theorem spare_safe_fcfs : SafeWrites safeRem "rem" fcfs = true := by decide +kernel

/-- **The spare counter is never overdrawn (EASY).** In the environment a command's checks
read, when they all hold and the spare read is not negative, no value the command writes to
it is: a job that ends after the reservation is always taken from what the counter says is
spare. -/
theorem spare_never_negative : ∀ c ∈ easy.commands, ∀ env, firstFailure env c.checks = none →
    notNegative (env.get "c.rem") → ∀ e ∈ writesOf "c" "rem" c, notNegative (e.eval env) :=
  never_negative (safe := safeRem) safeRem_sound spare_safe_easy

/-! ### 4. The backfill guard -/

/-- **EASY's backfill guard.** `backfill_start` runs only when the job fits now and ends by
the head's reservation or fits in the processors spare at it; `submit_start` runs only when
the new job fits now and, if a head waits, the same holds. Both are commands of `easy`. -/
theorem backfill_guard :
    backfillStart ∈ easy.commands ∧ Easy.submitStartE ∈ easy.commands ∧
    (∀ env, firstFailure env backfillStart.checks = none →
      ((backfills "y").eval env).truthy = true) ∧
    (∀ env, firstFailure env Easy.submitStartE.checks = none →
      ((Easy.startsWhen newSpares).eval env).truthy = true) :=
  ⟨by decide +kernel, by decide +kernel,
   fun _ ok => stated (holds_of_none ok) (by decide +kernel),
   fun _ ok => stated (holds_of_none ok) (by decide +kernel)⟩

end Proofs

namespace Reach

open Memex Memex.KernelApp Proofs

/-- A cluster's free count is not a negative integer. -/
def freeExpr : Expr := .not (.lt (.field "free") (.lit (.int 0)))

theorem freeExpr_meaning (now : Int) (fields : Record) :
    (freeExpr.eval (("now", .int now) :: fields)).truthy = true ↔ notNegative (fields.get "free") := by
  have g : Record.get (("now", Value.int now) :: fields) "free" = fields.get "free" := by
    simp [Record.get]
  simp only [freeExpr, Expr.eval, g, Value.truthy_bool, Bool.not_eq_true']
  cases fields.get "free" with
  | int k => simp [ltV, notNegative]
  | none | bool | str => simp [ltV, notNegative]

/-! ### Names (re-proved: the binding module is not shipped with the checker) -/

theorem bytes_name (alias field : String) : (alias ++ "." ++ field).toByteArray.data.toList =
    alias.toByteArray.data.toList ++ 46 :: field.toByteArray.data.toList := by
  have dot : ".".toByteArray.data.toList = [46] := by decide
  simp [String.toByteArray_append, dot]

theorem split_first {a b c d : List UInt8} (ha : 46 ∉ a) (hb : 46 ∉ b)
    (eq : a ++ 46 :: c = b ++ 46 :: d) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at eq
      exact absurd (eq.1 ▸ List.mem_cons_self) hb
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at eq
      exact absurd (eq.1 ▸ List.mem_cons_self) ha
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at eq
      rw [eq.1, ih (fun m => ha (List.mem_cons_of_mem _ m))
        (fun m => hb (List.mem_cons_of_mem _ m)) eq.2]

theorem alias_of_name {a b f g : String} (ha : qualifiedId a = false) (hb : qualifiedId b = false)
    (eq : a ++ "." ++ f = b ++ "." ++ g) : a = b := by
  have bytes := congrArg (fun s : String => s.toByteArray.data.toList) eq
  simp only [bytes_name] at bytes
  have same := split_first (by simpa [qualifiedId] using ha) (by simpa [qualifiedId] using hb) bytes
  exact String.toByteArray_inj.1 (ByteArray.ext (Array.toList_inj.1 same))

theorem id_name (alias : String) : alias ++ ".id" = alias ++ "." ++ "id" := by
  rw [String.append_assoc]; rfl

theorem get_prefixed {alias other f : String} (ha : qualifiedId alias = false)
    (ho : qualifiedId other = false) (ne : other ≠ alias) (env : Record) :
    ∀ fields : Record, Record.get (prefixed other fields ++ env) (alias ++ "." ++ f) =
      env.get (alias ++ "." ++ f)
  | [] => rfl
  | (k, v) :: rest => by
    have differs : other ++ "." ++ k ≠ alias ++ "." ++ f := fun eq => ne (alias_of_name ho ha eq)
    show (if other ++ "." ++ k = alias ++ "." ++ f then v else
      Record.get (prefixed other rest ++ env) (alias ++ "." ++ f)) = _
    rw [ite_eq_right differs]
    exact get_prefixed ha ho ne env rest

theorem get_bound {alias other f : String} (ha : qualifiedId alias = false)
    (ho : qualifiedId other = false) (ne : other ≠ alias) (env fields : Record) (id : Value) :
    Record.get ((other ++ ".id", id) :: prefixed other fields ++ env) (alias ++ "." ++ f) =
      env.get (alias ++ "." ++ f) := by
  have differs : other ++ ".id" ≠ alias ++ "." ++ f := fun eq =>
    ne (alias_of_name ho ha (by rw [← id_name]; exact eq))
  show (if other ++ ".id" = alias ++ "." ++ f then id else
    Record.get (prefixed other fields ++ env) (alias ++ "." ++ f)) = _
  rw [ite_eq_right differs]
  exact get_prefixed ha ho ne env fields

/-! ### Records -/

def nn (p : String × Value) : Bool := p.2 != .none

theorem get_none {k : String} : ∀ {l : Record}, (∀ p ∈ l, p.1 ≠ k) → Record.get l k = .none
  | [], _ => rfl
  | (k', v) :: rest, h => by
    have ne : k' ≠ k := h (k', v) List.mem_cons_self
    simp only [Record.get, ne, ↓reduceIte]
    exact get_none fun p m => h p (List.mem_cons_of_mem _ m)

/-- What a record reads for `k` is `none` or the value of some entry named `k`. -/
theorem get_mem {k : String} : ∀ (l : Record), Record.get l k = .none ∨ (k, Record.get l k) ∈ l
  | [] => Or.inl rfl
  | (k', v) :: rest => by
    by_cases same : k' = k
    · subst same; right; simp [Record.get]
    · rcases get_mem (k := k) rest with h | h
      · left; simp [Record.get, same, h]
      · right; simp only [Record.get, same, ↓reduceIte]; exact List.mem_cons_of_mem _ h

theorem get_append {k : String} : ∀ (a b : Record),
    Record.get (a ++ b) k = (if a.any (·.1 == k) then Record.get a k else Record.get b k)
  | [], b => by simp
  | (k', v) :: rest, b => by
    by_cases same : k' = k
    · subst same; simp [Record.get]
    · have ne : (k' == k) = false := by simp [same]
      simp only [List.cons_append, Record.get, same, ↓reduceIte, List.any_cons, ne,
        Bool.false_or]
      exact get_append rest b

theorem mem_assign {env : Record} {fs : List (String × Expr)} {k : String} {v : Value}
    (m : (k, v) ∈ assign env fs) : ∃ e ∈ pick k fs, v = e.eval env := by
  simp only [assign, List.mem_map] at m
  obtain ⟨⟨k', e⟩, inFs, eq⟩ := m
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  refine ⟨e, ?_, rfl⟩
  simp only [pick, List.mem_filterMap]
  exact ⟨(k', e), inFs, by simp⟩

/-- The value a create or update leaves for `free`, when every value it may assign is safe. -/
theorem assigned_safe {env : Record} {fs : List (String × Expr)}
    (safe : ∀ e ∈ pick "free" fs, notNegative (e.eval env)) :
    notNegative (Record.get ((assign env fs).filter nn) "free") := by
  rcases get_mem (k := "free") ((assign env fs).filter nn) with h | h
  · rw [h]; trivial
  · obtain ⟨e, pe, eq⟩ := mem_assign (List.mem_filter.1 h).1
    rw [eq]; exact safe e pe

theorem get_filter_key {k : String} (f : String → Bool) : ∀ (l : Record),
    Record.get (l.filter fun p => f p.1) k = (if f k then Record.get l k else .none)
  | [] => by simp [Record.get]
  | (k', v) :: rest => by
    by_cases same : k' = k
    · subst same
      cases hf : f k' <;> simp [List.filter, hf, Record.get, get_filter_key f rest]
    · cases hf : f k' <;> simp [List.filter, hf, Record.get, same, get_filter_key f rest]

theorem overlay_safe {old : Record} {env : Record} {fs : List (String × Expr)}
    (pre : notNegative (old.get "free"))
    (safe : ∀ e ∈ pick "free" fs, notNegative (e.eval env)) :
    notNegative (Record.get (overlay old (assign env fs)) "free") := by
  unfold overlay
  rw [get_append]
  split
  · exact assigned_safe safe
  · have := get_filter_key (k := "free")
      (fun k => !(assign env fs).any fun (k', _) => k' == k) old
    simp only at this
    rw [this]
    split
    · exact pre
    · trivial

/-! ### The names a write of `free` reads, and the forms it takes -/

def protectedAliases : List String := ["c", "x", "y", "input"]

/-- The names a safe write of `free` reads, as alias and field. -/
def readNames : List (String × String) :=
  [("c", "free"), ("x", "procs"), ("y", "procs"), ("input", "procs"), ("input", "total")]

def Agree (env env0 : Record) : Prop :=
  ∀ p ∈ readNames, Record.get env (p.1 ++ "." ++ p.2) = Record.get env0 (p.1 ++ "." ++ p.2)

theorem agree_bound {a : String} {env env0 : Record} (plain : qualifiedId a = false)
    (out : protectedAliases.contains a = false) (h : Agree env env0) (fs : Record) (v : Value) :
    Agree ((a ++ ".id", v) :: prefixed a fs ++ env) env0 := by
  intro p mem
  have hp : qualifiedId p.1 = false ∧ a ≠ p.1 := by
    simp only [readNames, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by decide, fun eq => ?_⟩ <;> subst eq <;> simp [protectedAliases] at out
  rw [get_bound hp.1 plain hp.2]
  exact h p mem

/-- A write of `free` through the cluster alias: take a job's processors or give them back. -/
def updateForm (checks : List Check) : Expr → Bool
  | .sub (.field a) (.field p) => a == "c.free" &&
      (p == "x.procs" || p == "y.procs" || p == "input.procs") &&
      states checks (le (.field p) (.field "c.free"))
  | .add (.field a) (.field p) => a == "c.free" && p == "x.procs" &&
      states checks (.lt (.lit (.int 0)) (.field p))
  | _ => false

/-- A created cluster's `free`: its size, checked positive. -/
def createForm (checks : List Check) (e : Expr) : Bool :=
  e == .field "input.total" && states checks (.lt (.lit (.int 0)) (.field "input.total"))

theorem agree_get {env env0 : Record} (h : Agree env env0) {a f : String}
    (m : (a, f) ∈ readNames) : Record.get env (a ++ "." ++ f) = Record.get env0 (a ++ "." ++ f) :=
  h (a, f) m

theorem updateForm_sound {checks : List Check} {e : Expr} (h : updateForm checks e = true)
    {env env0 : Record} (ok : ∀ c ∈ checks, (c.holds.eval env0).truthy = true)
    (agree : Agree env env0) (pre : notNegative (Record.get env0 "c.free")) :
    notNegative (e.eval env) := by
  have same : e.eval env = e.eval env0 := by
    unfold updateForm at h
    split at h
    · rename_i a p
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
      obtain ⟨⟨rfl, hp⟩, _⟩ := h
      have c := agree_get agree (a := "c") (f := "free") (by decide)
      have q : Record.get env p = Record.get env0 p := by
        rcases hp with (rfl | rfl) | rfl
        · exact agree_get agree (a := "x") (f := "procs") (by decide)
        · exact agree_get agree (a := "y") (f := "procs") (by decide)
        · exact agree_get agree (a := "input") (f := "procs") (by decide)
      simp only [Expr.eval]
      rw [show "c.free" = "c" ++ "." ++ "free" from rfl, c, q]
    · rename_i a p
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, _⟩ := h
      have c := agree_get agree (a := "c") (f := "free") (by decide)
      have q := agree_get agree (a := "x") (f := "procs") (by decide)
      simp only [Expr.eval]
      rw [show "c.free" = "c" ++ "." ++ "free" from rfl, c,
        show "x.procs" = "x" ++ "." ++ "procs" from rfl, q]
    · cases h
  rw [same]
  have safe : safeFree checks e = true := by
    unfold updateForm at h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, _⟩, st⟩ := h
      simp [safeFree, freeF, st]
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, st⟩ := h
      simp [safeFree, freeF, st]
    · cases h
  exact safeFree_sound safe ok pre

theorem createForm_sound {checks : List Check} {e : Expr} (h : createForm checks e = true)
    {env env0 : Record} (ok : ∀ c ∈ checks, (c.holds.eval env0).truthy = true)
    (agree : Agree env env0) : notNegative (e.eval env) := by
  simp only [createForm, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, st⟩ := h
  obtain ⟨j, hp, pos⟩ := lt_zero (held ok st)
  have q := agree_get agree (a := "input") (f := "total") (by decide)
  simp only [Expr.eval] at hp ⊢
  rw [show "input.total" = "input" ++ "." ++ "total" from rfl, q]
  rw [show "input.total" = "input" ++ "." ++ "total" from rfl] at hp
  rw [hp]; simp only [notNegative]; omega

/-! ### Every write a command makes keeps `free` safe -/

def effectOk (checks : List Check) : KernelApp.Effect → Bool
  | .update a fs => (pick "free" fs).all fun e => a == "c" && updateForm checks e
  | .create _ t fs => t != "cluster" || (pick "free" fs).all (createForm checks)
  | _ => false

def isUpdate : KernelApp.Effect → Bool
  | .update _ _ => true
  | _ => false

/-- Every effect is safe, and every create but a last one has a plain alias no safe write
reads, so the names a later write reads are the ones the checks read. -/
def effectsOk (checks : List Check) : List KernelApp.Effect → Bool
  | [] => true
  | e :: rest => effectOk checks e &&
      (match e with
       | .create a _ _ => (qualifiedId a == false && !protectedAliases.contains a) || rest.isEmpty
       | _ => true) && effectsOk checks rest

/-- What a write must do for the promise: a created cluster's `free` and an updated
record's `free` are never negative, given the old one was not. -/
def WriteOk (w : Write) : Prop :=
  (w.created = true → w.type = "cluster" → notNegative (Record.get (w.fields.filter nn) "free")) ∧
  (w.created = false → ∀ old : Record, notNegative (Record.get old "free") →
    notNegative (Record.get (overlay old w.fields) "free"))

theorem effects_ok {bs : List Binding} {checks : List Check} {env0 : Record}
    (ok : ∀ c ∈ checks, (c.holds.eval env0).truthy = true) :
    ∀ (effs : List KernelApp.Effect) (env : Record) (ids : List String) (ws : List Write),
      applyEffects bs env effs ids = some ws → effectsOk checks effs = true →
      ((effs.any isUpdate) = true → notNegative (Record.get env0 "c.free")) →
      Agree env env0 → ∀ w ∈ ws, WriteOk w
  | [], _, _, ws, run, _, _, _ => by
    simp [applyEffects] at run; subst run; simp
  | .create a t fs :: rest, env, ids, ws, run, eok, pre, agree => by
    cases ids with
    | nil => simp [applyEffects] at run
    | cons id ids =>
      simp only [applyEffects, Option.map_eq_some_iff] at run
      obtain ⟨ws', next, rfl⟩ := run
      simp only [effectsOk, effectOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
        List.all_eq_true] at eok
      obtain ⟨⟨hc, ha⟩, hrest⟩ := eok
      intro w mem
      rcases List.mem_cons.1 mem with rfl | mem
      · refine ⟨fun _ ht => ?_, fun h => by simp at h⟩
        rcases hc with h | h
        · exact absurd ht h
        · exact assigned_safe fun e pe => createForm_sound (h e pe) ok agree
      · rcases ha with ha | ha
        · simp only [beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at ha
          exact effects_ok ok rest _ ids ws' next hrest
            (fun u => pre (by simp [List.any_cons, u]))
            (agree_bound ha.1 ha.2 agree _ _) w mem
        · simp only [List.isEmpty_iff] at ha
          subst ha
          simp [applyEffects] at next
          subst next
          cases mem
  | .update a fs :: rest, env, ids, ws, run, eok, pre, agree => by
    simp only [applyEffects] at run
    split at run
    · rename_i id b _ _
      simp only [Option.map_eq_some_iff] at run
      obtain ⟨ws', next, rfl⟩ := run
      simp only [effectsOk, effectOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at eok
      obtain ⟨⟨hu, -⟩, hrest⟩ := eok
      have hpre := pre (by simp [List.any_cons, isUpdate])
      intro w mem
      rcases List.mem_cons.1 mem with rfl | mem
      · refine ⟨fun h => by simp at h, fun _ old hold => ?_⟩
        exact overlay_safe hold fun e pe => updateForm_sound (hu e pe).2 ok agree hpre
      · exact effects_ok ok rest env ids ws' next hrest
          (fun _ => hpre) agree w mem
    · cases run
  | .move _ _ _ :: _, _, _, _, _, eok, _, _ => by simp [effectsOk, effectOk] at eok
  | .addLink _ _ _ :: _, _, _, _, _, eok, _, _ => by simp [effectsOk, effectOk] at eok
  | .removeLink _ _ _ :: _, _, _, _, _, eok, _, _ => by simp [effectsOk, effectOk] at eok
  | .moveScope _ _ :: _, _, _, _, _, eok, _, _ => by simp [effectsOk, effectOk] at eok
  | .moveBetween _ _ _ _ :: _, _, _, _, _, eok, _, _ => by simp [effectsOk, effectOk] at eok

/-! ### What a command reads as `c.free` is a stored cluster's `free` -/

theorem get_prefixed_own (a f : String) (env : Record) : ∀ fields : Record,
    Record.get (prefixed a fields ++ env) (a ++ "." ++ f) =
      (if fields.any (·.1 == f) then Record.get fields f else Record.get env (a ++ "." ++ f))
  | [] => by simp [prefixed]
  | (k, v) :: rest => by
    by_cases same : k = f
    · subst same; simp [prefixed, Record.get]
    · have ne : a ++ "." ++ k ≠ a ++ "." ++ f := fun eq => same ((String.append_right_inj _).1 eq)
      have nb : (k == f) = false := by simp [same]
      have ih := get_prefixed_own a f env rest
      simp only [prefixed, List.map_cons, List.cons_append, Record.get, ne, ↓reduceIte,
        List.any_cons, nb, Bool.false_or, same] at ih ⊢
      exact ih

/-- The record names the kernel supplies before any binding hold no `c.free`. -/
theorem initialEnv_cfree (store : Store) (inputs : Record) (actor : String) (now : Int) :
    Record.get (initialEnv store inputs actor now) ("c" ++ "." ++ "free") = .none := by
  apply get_none
  intro p mem eq
  unfold initialEnv at mem
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with (m | m | m) | m
  · simp only [prefixed, List.mem_map] at m
    obtain ⟨⟨k, v⟩, _, rfl⟩ := m
    exact absurd (alias_of_name (by decide) (by decide) eq) (by decide)
  · subst m; exact absurd eq (by simp only; decide)
  · subst m; exact absurd eq (by simp only; decide)
  · simp only [standing, List.mem_filterMap] at m
    obtain ⟨r, _, hr⟩ := m
    split at hr
    · split at hr
      · rename_i key _
        cases hr
        have : standingName key = "broken" ++ "." ++ key := by
          simp [standingName]
        rw [this] at eq
        exact absurd (alias_of_name (by decide) (by decide) eq) (by decide)
      · cases hr
    · cases hr

def plainAfter (b : Binding) : Bool :=
  b.alias != "c" && qualifiedId b.alias == false && (Keyed.keyParts? b.source).isNone

theorem found_mem {store : Store} {v : Option String} {r : Stored}
    (h : (v >>= store.find) = some r) : r ∈ store := by
  cases v with
  | none => cases h
  | some id => exact List.mem_of_find?_eq_some h

theorem get_cons_ne {k f : String} {v : Value} {rest : Record} (h : k ≠ f) :
    Record.get ((k, v) :: rest) f = Record.get rest f := by
  simp [Record.get, h]

/-- One binding by id: what `bindAll` does with it. -/
theorem bindAll_step {store : Store} {inp : String → Value} {look : Keyed.Look}
    {alias type : String} {source : Source} {optional : Bool} {rest : List Binding}
    {env env' : Record} (nokey : Keyed.keyParts? source = none)
    (ran : bindAll store (⟨alias, type, source, optional⟩ :: rest) env inp look = some env') :
    ∃ mid, bindAll store rest mid inp look = some env' ∧
      (mid = env ∨ ∃ r ∈ store, r.type = type ∧
        mid = (alias ++ ".id", .str r.id) :: prefixed alias r.fields ++ env ∧
        asId (match source with
          | .input name => env.get ("input." ++ name)
          | .field a f => env.get (a ++ "." ++ f)
          | .unique _ => .none) >>= store.find = some r) := by
  cases source with
  | unique parts => simp [Keyed.keyParts?] at nokey
  | input name =>
    dsimp only [bindAll, Keyed.keyParts?] at ran
    split at ran
    · rename_i r found
      split at ran
      · rename_i ht
        exact ⟨_, ran, Or.inr ⟨r, found_mem found, ht, rfl, found⟩⟩
      · cases ran
    · split at ran
      · exact ⟨env, ran, Or.inl rfl⟩
      · cases ran
  | field a f =>
    dsimp only [bindAll, Keyed.keyParts?] at ran
    split at ran
    · rename_i r found
      split at ran
      · rename_i ht
        exact ⟨_, ran, Or.inr ⟨r, found_mem found, ht, rfl, found⟩⟩
      · cases ran
    · split at ran
      · exact ⟨env, ran, Or.inl rfl⟩
      · cases ran

/-- Later bindings that are plain and not `c` leave what `c.free` reads. -/
theorem keeps_cfree {store : Store} {inp : String → Value} {look : Keyed.Look} :
    ∀ (bs : List Binding) (env env' : Record), bs.all plainAfter = true →
      bindAll store bs env inp look = some env' →
      Record.get env' ("c" ++ "." ++ "free") = Record.get env ("c" ++ "." ++ "free")
  | [], env, env', _, ran => by simp [bindAll] at ran; subst ran; rfl
  | ⟨alias, type, source, optional⟩ :: rest, env, env', ok, ran => by
    simp only [List.all_cons, Bool.and_eq_true, plainAfter, bne_iff_ne, ne_eq, beq_iff_eq,
      Option.isNone_iff_eq_none] at ok
    obtain ⟨⟨⟨nc, plain⟩, nokey⟩, okRest⟩ := ok
    obtain ⟨mid, next, how⟩ := bindAll_step nokey ran
    rw [keeps_cfree rest mid env' okRest next]
    rcases how with rfl | ⟨r, _, _, rfl, _⟩
    · rfl
    · exact get_bound (by decide) plain nc env _ _

def bindingsOk : List Binding → Bool
  | [] => true
  | b :: rest => b == theCluster && rest.all plainAfter

/-- With the cluster bound first, `c.free` is a stored cluster's `free`, or nothing. -/
theorem bound_cfree {store : Store} {bs : List Binding} {env0 env : Record}
    {inp : String → Value} {look : Keyed.Look}
    (ok : bindingsOk bs = true) (ran : bindAll store bs env0 inp look = some env)
    (start : Record.get env0 ("c" ++ "." ++ "free") = .none) :
    Record.get env ("c" ++ "." ++ "free") = .none ∨
      ∃ r ∈ store, r.type = "cluster" ∧
        Record.get env ("c" ++ "." ++ "free") = Record.get r.fields "free" := by
  cases bs with
  | nil => simp [bindAll] at ran; subst ran; exact Or.inl start
  | cons b rest =>
    simp only [bindingsOk, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨rfl, okRest⟩ := ok
    obtain ⟨mid, next, how⟩ := bindAll_step (by rfl) ran
    rw [keeps_cfree rest mid env okRest next]
    rcases how with rfl | ⟨r, rm, rt, rfl, _⟩
    · exact Or.inl start
    · have hid : ("c" ++ ".id" : String) ≠ "c" ++ "." ++ "free" := by decide
      rw [List.cons_append, get_cons_ne hid, get_prefixed_own]
      split
      · exact Or.inr ⟨r, rm, rt, rfl⟩
      · exact Or.inl start

/-! ### The promise -/

/-- The promise, backed by the theorem about the version that declares it. -/
def promiseFor (theoremName : String) : Promise where
  id := "free_not_negative"
  record := "cluster"
  sentence := "A cluster never has fewer than zero free processors."
  holds := .expr freeExpr
  backing := .preserved theoremName

def freePromise : Promise := promiseFor ""

def CommandOk (c : Command) : Bool :=
  c.orCreate.isNone && effectsOk c.checks c.effects && bindingsOk c.bindings

theorem run_parts {c : Command} (plain : c.orCreate = none) {store : Store} {inputs : Record}
    {actor : String} {now : Int} {ids : List String} {ws : List Write}
    (ran : c.run store inputs actor now ids = .writes ws) :
    ∃ env, bindAll store c.bindings (initialEnv store inputs actor now) = some env ∧
      firstFailure env c.checks = none ∧ applyEffects c.bindings env c.effects ids = some ws := by
  unfold Command.run at ran
  rw [Command.planned_plain plain] at ran
  split at ran
  · cases ran
  · rename_i env bound
    split at ran
    · cases ran
    · rename_i none
      split at ran
      · rename_i list ap
        cases ran
        exact ⟨env, bound, none, ap⟩
      · cases ran

def RowsOk (store : Store) : Prop :=
  ∀ row ∈ store, row.type = "cluster" → notNegative (Record.get row.fields "free")

theorem fold_rows (scope : String) : ∀ (ws : List Write) (store : Store),
    (∀ w ∈ ws, WriteOk w) → RowsOk store → RowsOk (ws.foldl (applyWrite scope) store)
  | [], store, _, h => h
  | w :: rest, store, ok, h => by
    apply fold_rows scope rest _ (fun x m => ok x (List.mem_cons_of_mem _ m))
    have wok := ok w List.mem_cons_self
    intro row mem ht
    unfold applyWrite at mem
    split at mem
    · rename_i created
      simp only [List.mem_append, List.mem_singleton] at mem
      rcases mem with m | rfl
      · exact h row m ht
      · exact wok.1 created ht
    · rename_i notCreated
      simp only [List.mem_map] at mem
      obtain ⟨old, m, rfl⟩ := mem
      by_cases same : (old.id == w.id) = true
      · simp only [same, ↓reduceIte] at ht ⊢
        exact wok.2 (by simpa using notCreated) old.fields (h old m ht)
      · simp only [same, Bool.false_eq_true, ↓reduceIte] at ht ⊢
        exact h old m ht

theorem free_preserved (name : String) (app : App) (ok : app.commands.all CommandOk = true) :
    (promiseFor name).Preserved app := by
  refine ⟨freeExpr, rfl, ?_⟩
  intro command mem scope store inputs actor now ids pre
  obtain ⟨e, he, rows⟩ := pre
  cases he
  have rowsOk : RowsOk store := fun row m ht => (freeExpr_meaning now _).1 (rows row m ht)
  refine ⟨freeExpr, rfl, fun row m ht => (freeExpr_meaning now _).2 ?_⟩
  have cok := List.all_eq_true.1 ok command mem
  simp only [CommandOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at cok
  obtain ⟨⟨plain, eff⟩, binds⟩ := cok
  cases hr : command.run store inputs actor now ids with
  | missing => simp only [hr, Outcome.apply] at m; exact rowsOk row m ht
  | refused _ _ => simp only [hr, Outcome.apply] at m; exact rowsOk row m ht
  | writes ws =>
    simp only [hr, Outcome.apply] at m
    obtain ⟨env, bound, checks, ap⟩ := run_parts plain hr
    have holds := holds_of_none checks
    have pre : notNegative (Record.get env "c.free") := by
      rcases bound_cfree binds bound (initialEnv_cfree store inputs actor now) with h | ⟨r, rm, rt, h⟩
      · rw [show "c.free" = "c" ++ "." ++ "free" from rfl, h]; trivial
      · rw [show "c.free" = "c" ++ "." ++ "free" from rfl, h]; exact rowsOk r rm rt
    have wok := effects_ok holds command.effects env ids ws ap eff (fun _ => pre)
      (fun _ _ => rfl)
    exact fold_rows scope ws store wok rowsOk row m ht


end Reach

/-! ## Explanations (the install gate)

Notes, named conditions and named quantities. They change nothing the app does: the
behavior digest of each version (a digest of the exported types and commands) is the one
registered before this was written. -/

namespace Explain

def fieldNote (type field label : String) (unit : Option String := none) : Note :=
  { subject := .field type field, label, unit }

def us : Option String := some "microseconds"
def cpus : Option String := some "processors"

def clusterNotes : List Note := [
  fieldNote "cluster" "total" "Processors in the cluster" cpus,
  fieldNote "cluster" "free" "Free processors" cpus,
  fieldNote "cluster" "clock" "Simulated time of the current call" us,
  fieldNote "cluster" "phase" "Scheduling phase",
  fieldNote "cluster" "after_walk" "Phase after the reservation walk",
  fieldNote "cluster" "ended" "Jobs ended in this call",
  fieldNote "cluster" "has_prio" "A head job holds a reservation",
  fieldNote "cluster" "exp" "Head job's reserved start" us,
  fieldNote "cluster" "rem" "Processors spare at the reservation" cpus,
  fieldNote "cluster" "acc" "Processors released so far in the walk" cpus,
  fieldNote "cluster" "need" "Processors the head job needs" cpus,
  fieldNote "cluster" "cursor" "Job the current step looks at",
  fieldNote "cluster" "qhead" "Queue's head marker",
  fieldNote "cluster" "qtail" "Queue's tail marker",
  fieldNote "cluster" "hhead" "Running list's head marker",
  fieldNote "cluster" "htail" "Running list's tail marker",
  fieldNote "cluster" "started" "Jobs started" (some "jobs"),
  fieldNote "cluster" "finished" "Jobs finished" (some "jobs")]

def jobNotes : List Note := [
  fieldNote "job" "cluster" "Cluster",
  fieldNote "job" "name" "Job name",
  fieldNote "job" "procs" "Processors asked for" cpus,
  fieldNote "job" "walltime" "Walltime" us,
  fieldNote "job" "submitted" "Submitted at" us,
  fieldNote "job" "state" "State",
  fieldNote "job" "qprev" "Previous waiting job",
  fieldNote "job" "qnext" "Next waiting job",
  fieldNote "job" "hprev" "Running job ending before",
  fieldNote "job" "hnext" "Running job ending after",
  fieldNote "job" "hend" "Walltime end" us,
  fieldNote "job" "started_at" "Started at" us,
  fieldNote "job" "ended_at" "Ended at" us]

def inputLabel : String → String × Option String
  | "cluster" => ("Cluster", none)
  | "at" => ("Simulated time of the call", us)
  | "job" => ("Job that ended", none)
  | "witness" => ("Running job the started job goes after", none)
  | "name" => ("Job name", none)
  | "procs" => ("Processors asked for", cpus)
  | "walltime" => ("Walltime", us)
  | "total" => ("Processors in the cluster", cpus)
  | other => (other, none)

def inputNotes (cs : List Command) : List Note :=
  cs.flatMap fun c => c.params.map fun p =>
    let (label, unit) := inputLabel p.name
    { subject := .input c.name p.name, label, unit }

def purposeOf : String → String
  | "create_cluster" => "Create a cluster of identical processors and its empty lists."
  | "link_sentinels" => "Link the markers at both ends of the cluster's two lists."
  | "begin_call" => "Start a scheduler call at its simulated time."
  | "end_job" => "Record that a running job ended and free its processors."
  | "settle" => "After jobs end, start the oldest waiting jobs if the policy says so."
  | "drain_start" => "Start the oldest waiting job, which fits now."
  | "drain_empty" => "Nothing waits: the call has nothing more to start."
  | "drain_block" => "The oldest waiting job does not fit: it is the head."
  | "walk_found" => "The running job whose end frees enough for the head: reserve there."
  | "walk_next" => "Not enough is freed yet: walk on to the next running job."
  | "backfill_done" => "No waiting job is left to try, or no processor is free."
  | "backfill_start" => "Start a waiting job ahead of the head: it does not delay it."
  | "backfill_skip" => "Pass over a waiting job that would delay the head or does not fit."
  | "submit_start" => "A new job starts now."
  | "submit_queue" => "A new job waits at the end of the queue."
  | "submit_prio" => "A new job does not fit and nobody waits: it is the head."
  | _ => "A scheduler command."

def commandNotes (cs : List Command) : List Note :=
  cs.map fun c => { subject := .command c.name, purpose := purposeOf c.name }

def cond (id meaning : String) (e : Expr) (yes no : Record) : Condition :=
  { id, meaning, holds := .expr e, examples := [{ env := yes, holds := true }, { env := no, holds := false }] }

def qty (id meaning : String) (unit : Option String) (e : Expr) (env : Record) (v : Value) : Quantity :=
  { id, meaning, unit, value := .expr e, examples := [{ env, value := v }] }

def i (k : String) (v : Int) : String × Value := (k, .int v)
def b (k : String) (v : Bool) : String × Value := (k, .bool v)
def st (k v : String) : String × Value := (k, .str v)

/-! ### Named quantities -/

def quantities (policy : String) : List Quantity := [
  qty "end_x" "When the oldest waiting job would end if it started now." us (endOf "x")
    [i "c.clock" 100, i "x.walltime" 50] (.int 150),
  qty "end_y" "When the job looked at would end if it started now." us (endOf "y")
    [i "c.clock" 100, i "y.walltime" 50] (.int 150),
  qty "end_new" "When the new job would end if it started now." us newEnd
    [i "c.clock" 100, i "input.walltime" 50] (.int 150),
  qty "freed" "Free processors once the ended job's are back." cpus (.add (f "c.free") (f "x.procs"))
    [i "c.free" 3, i "x.procs" 4] (.int 7),
  qty "released" "Processors free once this running job ends, with those walked past." cpus
    (.add (.add (f "c.free") (f "c.acc")) (f "h.procs")) [i "c.free" 1, i "c.acc" 2, i "h.procs" 3] (.int 6),
  qty "found_phase" "Backfill next if the walk was for it." none
    (.ite (.eq (f "c.after_walk") (s "backfill")) (s "backfill") (s "idle"))
    [st "c.after_walk" "backfill"] (.str "backfill"),
  qty "found_cursor" "The first job after the head, if backfilling comes next." none
    (.ite (.eq (f "c.after_walk") (s "backfill")) (f "p.qnext") (f "c.cursor"))
    [st "c.after_walk" "idle", st "c.cursor" "a"] (.str "a"),
  qty "spare_after_backfill" "The spare, less the job's processors if it ends after the reservation." cpus
    (.ite (crosses "y") (.sub (f "c.rem") (f "y.procs")) (f "c.rem"))
    [i "c.exp" 100, i "c.clock" 90, i "y.walltime" 50, i "c.rem" 5, i "y.procs" 2] (.int 3)] ++
  (if policy == "fcfs" then [
  qty "settle_phase_fcfs" "Drain the queue only when jobs ended." none
    (.ite (f "c.ended") (s "drain") (s "idle")) [b "c.ended" true] (.str "drain")] else [
  qty "settle_phase" "Drain the queue when the head may now fit or the queue has no head." none
    (.ite (.or (.and (f "c.ended") Easy.hasPrio) (.and (.not Easy.hasPrio) (.not queueEmpty)))
      (s "drain") (s "idle")) [b "c.ended" true, b "c.has_prio" true] (.str "drain"),
  qty "block_phase" "Walk the running list unless a reserved head waits with nothing free." none
    (.ite (.and Easy.hasPrio (le (f "c.free") (n 0))) (s "idle") (s "walk"))
    [b "c.has_prio" true, i "c.free" 0] (.str "idle"),
  qty "block_after" "Backfill after the walk only if a processor is free." none
    (.ite (.lt (n 0) (f "c.free")) (s "backfill") (s "idle")) [i "c.free" 2] (.str "backfill"),
  qty "spare_after_submit" "The spare, less the new job's processors if it ends after the reservation." cpus
    (.ite Easy.newCrosses (.sub (f "c.rem") (f "input.procs")) (f "c.rem"))
    [b "c.has_prio" true, i "c.exp" 100, i "c.clock" 90, i "input.walltime" 50, i "c.rem" 5,
     i "input.procs" 2] (.int 3)])

/-! ### Named conditions -/

def common : List Condition := [
  cond "not_backwards" "The call is not earlier than the last one." (le (f "c.clock") (f "input.at"))
    [i "c.clock" 1, i "input.at" 2] [i "c.clock" 3, i "input.at" 2],
  cond "not_overfreed" "Freeing the job's processors keeps the count within the cluster."
    (le (.add (f "c.free") (f "x.procs")) (f "c.total"))
    [i "c.free" 1, i "x.procs" 2, i "c.total" 4] [i "c.free" 3, i "x.procs" 2, i "c.total" 4],
  cond "fits_x" "The oldest waiting job fits in the free processors." (fitsNow "x")
    [i "x.procs" 2, i "c.free" 4] [i "x.procs" 5, i "c.free" 4],
  cond "not_fits_x" "The oldest waiting job does not fit in the free processors." (.not (fitsNow "x"))
    [i "x.procs" 5, i "c.free" 4] [i "x.procs" 2, i "c.free" 4],
  cond "witness_running" "The witness is a running job or the running list's head."
    (.or (.eq (f "a.state") (s "running")) (.eq (f "a.id") (f "c.hhead")))
    [st "a.state" "running"] [st "a.state" "queued", st "a.id" "a", st "c.hhead" "h"],
  cond "witness_before_x" "The witness ends no later than the oldest waiting job would."
    (le (f "a.hend") (endOf "x")) [i "a.hend" 1, i "c.clock" 1, i "x.walltime" 1]
    [i "a.hend" 5, i "c.clock" 1, i "x.walltime" 1],
  cond "witness_before_y" "The witness ends no later than the job looked at would."
    (le (f "a.hend") (endOf "y")) [i "a.hend" 1, i "c.clock" 1, i "y.walltime" 1]
    [i "a.hend" 5, i "c.clock" 1, i "y.walltime" 1],
  cond "witness_before_new" "The witness ends no later than the new job would."
    (le (f "a.hend") newEnd) [i "a.hend" 1, i "c.clock" 1, i "input.walltime" 1]
    [i "a.hend" 5, i "c.clock" 1, i "input.walltime" 1],
  cond "reached" "Enough processors are free once this running job ends."
    (le (f "c.need") (.add (.add (f "c.free") (f "c.acc")) (f "h.procs")))
    [i "c.need" 3, i "c.free" 1, i "c.acc" 1, i "h.procs" 1] [i "c.need" 9, i "c.free" 1, i "c.acc" 1, i "h.procs" 1],
  cond "not_reached" "Not enough processors are free yet when this running job ends."
    (.not (le (f "c.need") (.add (.add (f "c.free") (f "c.acc")) (f "h.procs"))))
    [i "c.need" 9, i "c.free" 1, i "c.acc" 1, i "h.procs" 1] [i "c.need" 3, i "c.free" 1, i "c.acc" 1, i "h.procs" 1],
  cond "bf_live" "A waiting job is left to try and a processor is free." bfLive
    [st "y.state" "queued", i "c.free" 1] [st "y.state" "sentinel", i "c.free" 1],
  cond "bf_over" "No waiting job is left to try, or no processor is free." (.not bfLive)
    [st "y.state" "sentinel", i "c.free" 1] [st "y.state" "queued", i "c.free" 1],
  cond "fits_y" "The job looked at fits in the free processors." (fitsNow "y")
    [i "y.procs" 2, i "c.free" 4] [i "y.procs" 5, i "c.free" 4],
  cond "ends_by_y" "The job looked at would end by the head's reserved start."
    (le (endOf "y") (f "c.exp")) [i "c.clock" 1, i "y.walltime" 1, i "c.exp" 5]
    [i "c.clock" 1, i "y.walltime" 9, i "c.exp" 5],
  cond "spares_y" "The job looked at ends by the reservation or fits in the spare processors." (spares "y")
    [i "c.clock" 1, i "y.walltime" 1, i "c.exp" 5, i "y.procs" 9, i "c.rem" 0]
    [i "c.clock" 1, i "y.walltime" 9, i "c.exp" 5, i "y.procs" 9, i "c.rem" 0],
  cond "backfills_y" "The job looked at fits now and does not delay the head." (backfills "y")
    [i "y.procs" 1, i "c.free" 4, i "c.clock" 1, i "y.walltime" 1, i "c.exp" 5, i "c.rem" 0]
    [i "y.procs" 9, i "c.free" 4, i "c.clock" 1, i "y.walltime" 1, i "c.exp" 5, i "c.rem" 0],
  cond "not_backfills_y" "The job looked at does not fit now or would delay the head." (.not (backfills "y"))
    [i "y.procs" 9, i "c.free" 4, i "c.clock" 1, i "y.walltime" 1, i "c.exp" 5, i "c.rem" 0]
    [i "y.procs" 1, i "c.free" 4, i "c.clock" 1, i "y.walltime" 1, i "c.exp" 5, i "c.rem" 0],
  cond "crosses_y" "The job looked at would end after the head's reserved start." (crosses "y")
    [i "c.exp" 1, i "c.clock" 1, i "y.walltime" 1] [i "c.exp" 9, i "c.clock" 1, i "y.walltime" 1],
  cond "within_cluster" "The job asks for no more processors than the cluster has."
    (le (f "input.procs") (f "c.total")) [i "input.procs" 2, i "c.total" 4] [i "input.procs" 9, i "c.total" 4],
  cond "backfill_next" "The walk was for a backfill." (.eq (f "c.after_walk") (s "backfill"))
    [st "c.after_walk" "backfill"] [st "c.after_walk" "idle"],
  cond "size_ok" "The job asks for one processor up to the whole cluster."
    (.and (.lt (n 0) (f "input.procs")) (le (f "input.procs") (f "c.total")))
    [i "input.procs" 2, i "c.total" 4] [i "input.procs" 9, i "c.total" 4],
  cond "new_fits" "The new job fits in the free processors." newFits
    [i "input.procs" 2, i "c.free" 4] [i "input.procs" 5, i "c.free" 4],
  cond "new_not_fits" "The new job does not fit in the free processors." (.not newFits)
    [i "input.procs" 5, i "c.free" 4] [i "input.procs" 2, i "c.free" 4]]

def fcfsConds : List Condition := [
  cond "jobs_ended" "Jobs ended in this call." (f "c.ended") [b "c.ended" true] [b "c.ended" false],
  cond "starts_fcfs" "Nobody waits and the new job fits."  Fcfs.startsNow
    [st "qh.qnext" "t", st "c.qtail" "t", i "input.procs" 1, i "c.free" 2]
    [st "qh.qnext" "j", st "c.qtail" "t", i "input.procs" 1, i "c.free" 2],
  cond "waits_fcfs" "Someone waits or the new job does not fit." (.not Fcfs.startsNow)
    [st "qh.qnext" "j", st "c.qtail" "t", i "input.procs" 1, i "c.free" 2]
    [st "qh.qnext" "t", st "c.qtail" "t", i "input.procs" 1, i "c.free" 2]]

def easyConds (guard admits : Expr) (extra : List Condition) : List Condition := extra ++ [
  cond "no_free" "No processor is free." (le (f "c.free") (n 0)) [i "c.free" 0] [i "c.free" 1],
  cond "a_free" "A processor is free." (.lt (n 0) (f "c.free")) [i "c.free" 1] [i "c.free" 0],
  cond "headless_queue" "Jobs wait and none of them is the head."
    (.and (.not Easy.hasPrio) (.not queueEmpty))
    [b "c.has_prio" false, st "qh.qnext" "j", st "c.qtail" "t"] [b "c.has_prio" true],
  cond "drain_needed" "Jobs ended with a head waiting, or jobs wait with no head."
    (.or (.and (f "c.ended") Easy.hasPrio) (.and (.not Easy.hasPrio) (.not queueEmpty)))
    [b "c.ended" true, b "c.has_prio" true] [b "c.ended" false, b "c.has_prio" true],
  cond "idle_head" "A reserved head waits and no processor is free."
    (.and Easy.hasPrio (le (f "c.free") (n 0))) [b "c.has_prio" true, i "c.free" 0]
    [b "c.has_prio" true, i "c.free" 2],
  cond "new_ends_by" "The new job would end by the head's reserved start." (le newEnd (f "c.exp"))
    [i "c.clock" 1, i "input.walltime" 1, i "c.exp" 5] [i "c.clock" 1, i "input.walltime" 9, i "c.exp" 5],
  cond "new_spares" "The new job ends by the reservation or fits in the spare processors." newSpares
    [i "c.clock" 1, i "input.walltime" 1, i "c.exp" 5, i "input.procs" 9, i "c.rem" 0]
    [i "c.clock" 1, i "input.walltime" 9, i "c.exp" 5, i "input.procs" 9, i "c.rem" 0],
  cond "new_crosses" "A head waits and the new job would end after its reserved start." Easy.newCrosses
    [b "c.has_prio" true, i "c.exp" 1, i "c.clock" 1, i "input.walltime" 1]
    [b "c.has_prio" false, i "c.exp" 1, i "c.clock" 1, i "input.walltime" 1],
  cond "settled" "A head waits, or nobody waits." (.or Easy.hasPrio queueEmpty)
    [b "c.has_prio" true] [b "c.has_prio" false, st "qh.qnext" "j", st "c.qtail" "t"],
  cond "guard" "The job looked at may be backfilled now." guard
    [i "y.procs" 1, i "c.free" 4, i "c.clock" 1, i "y.walltime" 1, i "c.exp" 5, i "c.rem" 0]
    [i "y.procs" 9, i "c.free" 4, i "c.clock" 1, i "y.walltime" 1, i "c.exp" 5, i "c.rem" 0],
  cond "not_guard" "The job looked at may not be backfilled now." (.not guard)
    [i "y.procs" 9, i "c.free" 4, i "c.clock" 1, i "y.walltime" 1, i "c.exp" 5, i "c.rem" 0]
    [i "y.procs" 1, i "c.free" 4, i "c.clock" 1, i "y.walltime" 1, i "c.exp" 5, i "c.rem" 0],
  cond "admits" "The new job does not delay the head." admits
    [i "c.clock" 1, i "input.walltime" 1, i "c.exp" 5, i "input.procs" 1, i "c.rem" 0]
    [i "c.clock" 1, i "input.walltime" 9, i "c.exp" 5, i "input.procs" 9, i "c.rem" 0],
  cond "starts_easy" "The new job fits and, if a head waits, does not delay it." (Easy.startsWhen admits)
    [i "input.procs" 1, i "c.free" 2, b "c.has_prio" false]
    [i "input.procs" 9, i "c.free" 2, b "c.has_prio" false],
  cond "waits_easy" "The new job does not fit, or would delay the waiting head." (.not (Easy.startsWhen admits))
    [i "input.procs" 9, i "c.free" 2, b "c.has_prio" false]
    [i "input.procs" 1, i "c.free" 2, b "c.has_prio" false]]

def shortExtra : List Condition := [
  cond "short_y" "The job looked at asks for at most two hours." (le (f "y.walltime") (n Easy.shortWalltime))
    [i "y.walltime" 1] [i "y.walltime" 9000000000],
  cond "new_short" "The new job asks for at most two hours." (le (f "input.walltime") (n Easy.shortWalltime))
    [i "input.walltime" 1] [i "input.walltime" 9000000000]]

def rationale (policy : String) (cs : List Command) (conds : List Condition) : Rationale :=
  { purpose := "Decide which waiting batch jobs start on a cluster of identical processors."
    conditions := common ++ conds
    quantities := quantities policy
    notes := clusterNotes ++ jobNotes ++ inputNotes cs ++ commandNotes cs }

end Explain

def easyRationale : Rationale :=
  Explain.rationale "easy" easy.commands (Explain.easyConds (backfills "y") newSpares [])
def noSpareRationale : Rationale :=
  Explain.rationale "easy" easyNoSpare.commands
    (Explain.easyConds (.and (backfills "y") (le (endOf "y") (f "c.exp")))
      (.and newSpares (le newEnd (f "c.exp"))) [])
def shortRationale : Rationale :=
  Explain.rationale "easy" easyShort.commands
    (Explain.easyConds (.and (backfills "y") (le (f "y.walltime") (n Easy.shortWalltime)))
      (.and newSpares (le (f "input.walltime") (n Easy.shortWalltime))) Explain.shortExtra)

/-- The installed versions: each version's commands with its explanations and the
promise that no cluster is ever over-allocated, backed by the theorem about that version. -/
def withPromise (r : Rationale) (theoremName : String) : Rationale :=
  { r with promises := [Reach.promiseFor theoremName] }

def fcfsRationale : Rationale := Explain.rationale "fcfs" fcfs.commands Explain.fcfsConds

def fcfsExplained : App :=
  { fcfs with rationale := withPromise fcfsRationale "BatsimSched.free_preserved_fcfs" }
def easyExplained : App :=
  { easy with rationale := withPromise easyRationale "BatsimSched.free_preserved_easy" }
def easyNoSpareExplained : App :=
  { easyNoSpare with
    rationale := withPromise noSpareRationale "BatsimSched.free_preserved_nospare" }
def easyShortExplained : App :=
  { easyShort with rationale := withPromise shortRationale "BatsimSched.free_preserved_short" }


/-- The explained versions, which the platform installs, have exactly these commands. -/
theorem Proofs.explained_same : fcfsExplained.commands = fcfs.commands ∧ easyExplained.commands = easy.commands ∧
    easyNoSpareExplained.commands = easyNoSpare.commands ∧
    easyShortExplained.commands = easyShort.commands := ⟨rfl, rfl, rfl, rfl⟩


/-! ### The installed versions keep the promise -/

/-- **Never over-allocated, in every reachable state.** For each installed version: from any
store in which no cluster has a negative free count, every command leaves none with one. -/
theorem free_preserved_fcfs :
    (Reach.promiseFor "BatsimSched.free_preserved_fcfs").Preserved fcfsExplained :=
  Reach.free_preserved _ fcfsExplained (by decide +kernel)

theorem free_preserved_easy :
    (Reach.promiseFor "BatsimSched.free_preserved_easy").Preserved easyExplained :=
  Reach.free_preserved _ easyExplained (by decide +kernel)

theorem free_preserved_nospare :
    (Reach.promiseFor "BatsimSched.free_preserved_nospare").Preserved easyNoSpareExplained :=
  Reach.free_preserved _ easyNoSpareExplained (by decide +kernel)

theorem free_preserved_short :
    (Reach.promiseFor "BatsimSched.free_preserved_short").Preserved easyShortExplained :=
  Reach.free_preserved _ easyShortExplained (by decide +kernel)

end BatsimSched
