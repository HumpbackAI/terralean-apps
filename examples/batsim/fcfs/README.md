# First come, first served

Version 1 of [`BatsimSched.lean`](../BatsimSched.lean) (`BatsimSched.fcfsExplained`), checked against
[batsched](https://gitlab.inria.fr/batsim/batsched) `fcfs` at commit `767d322` (LGPL-3.0),
run by the [Batsim](https://github.com/oar-team/batsim) 4.2.0 simulator (LGPL-3.0).

## The policy

The oldest waiting job starts as soon as enough processors are free; nothing overtakes it. When jobs end, the queue is started from the oldest while each fits. A new job starts at once only if nobody waits and it fits.

## What the app declares

- two record types: `cluster` (processors, free count, the phase of the current call and,
  for EASY, the head job's reservation) and `job` (processors, walltime, state, and its
  places in the queue and in the running list);
- 16 commands: setting up a cluster, a call's time, a job ending, the guarded steps that
  start or pass over waiting jobs and compute a reservation, and submitting a job;
- an explanation for every field, input, command and non-trivial check, and the promise
  that no cluster is ever over-allocated, proved in the same file.

## How the comparison turned out

313,360 scheduler calls on the three logs, 0 disagreements; with the app answering Batsim itself, 28,467 of 28,467 KTH jobs started at the same time on the same number of processors (Batsim's own output).

## Try it

[`workload-kth-200.json`](workload-kth-200.json) and [`platform.xml`](platform.xml) are
the first 200 jobs of the KTH-SP2 log and a 100-processor cluster in Batsim's formats.
Run Batsim with batsched's `fcfs` on them for the reference. Install the app (version 1
first, then upgrade one version at a time) and send each Batsim event as commands: a
`begin_call`, an `end_job` per ended job, `settle`, the steps, and a `submit_*` per
new job. Each job's `started_at` is then the reference's start time.
