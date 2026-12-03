# Batch-scheduling policies as TerraLean apps, checked against Batsim

These examples are two classic batch-scheduling policies written as one TerraLean app,
`batsim_sched`, and checked decision by decision against an outside reference: the
[Batsim](https://github.com/oar-team/batsim) simulator (4.2.0) driving the
[batsched](https://gitlab.inria.fr/batsim/batsched) schedulers at commit `767d322`.

| Example | Version | Reference | Scheduler calls checked | Disagreements | Jobs checked with the app driving Batsim |
| --- | --: | --- | --: | --: | --: |
| [First come, first served](fcfs/) | 1 | batsched `fcfs` | 313,360 | 0 | 28,467 of 28,467 identical |
| [EASY backfilling](easy/) | 2 | batsched `easy_bf_fast` | 316,671 | 0 | 28,467 of 28,467 identical |

Calls are on three cleaned logs of the [Parallel Workloads Archive](https://www.cs.huji.ac.il/labs/parallel/workload/logs.html)
(KTH-SP2, SDSC-SP2 and CTC-SP2). In each call the app was given the events batsched was
given and had to start exactly the jobs batsched started. Afterwards the app's own
records were read back and compared with the reference's decisions.

## The app

[`BatsimSched.lean`](BatsimSched.lean) holds both policies as versions of one app, plus two
EASY variants used to compare candidate policies (versions 3 and 4, not checked against a
reference). Every version keeps the same record types, so switching policy is an in-place
upgrade that keeps the queue and the running jobs. Switching FCFS to EASY mid-run, with up
to 155 jobs waiting, took 9 to 10 seconds from submitting the new version to it serving,
with every waiting job kept in order.

A command cannot loop, so a policy decides one record at a time. The waiting jobs and
the running jobs are linked lists. One scheduler call becomes a short sequence of commands,
and the steps are guarded: in any state at most one step command can run (a Lean theorem),
so the caller asks for the next step but cannot choose the branch.

Proved in Lean, about the app's model (not the platform's runtime):

- the step commands, and the submit commands, are mutually exclusive in every version;
- **no cluster is ever over-allocated**: in every reachable state its free-processor count
  is not negative (`Promise.Preserved`, declared as each version's promise);
- EASY's spare processors at the head job's reservation are never overdrawn by one
  command, and a job is backfilled only if it ends by the reservation or fits in the spare.

Not proved: that no job starves, and that the counters equal the processors really in use.

## Licences

Batsim and batsched are LGPL-3.0; nothing of theirs is copied here, the app only follows
batsched's published behaviour. The sample workloads are the first 200 jobs of the KTH-SP2
log (`KTH-SP2-1996-2.1-cln.swf`), converted to Batsim's format; the Parallel Workloads
Archive asks that its logs be cited (Feitelson, Tsafrir and Krakov, "Experience with using
the Parallel Workloads Archive", JPDC 2014). The full logs are at the archive.
