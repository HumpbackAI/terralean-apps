# EASY backfilling

Version 2 of [`BatsimSched.lean`](../BatsimSched.lean) (`BatsimSched.easyExplained`), checked against
[batsched](https://gitlab.inria.fr/batsim/batsched) `easy_bf_fast` at commit `767d322` (LGPL-3.0),
run by the [Batsim](https://github.com/oar-team/batsim) 4.2.0 simulator (LGPL-3.0).

## The policy

The oldest waiting job that does not fit gets a reservation: the earliest time enough processors are free if every running job runs to its walltime, and how many are spare then. A later job may start first only if it fits now and either ends by the reservation or fits in the spare processors; one that ends after it takes its processors from the spare.

## What the app declares

- two record types: `cluster` (processors, free count, the phase of the current call and,
  for EASY, the head job's reservation) and `job` (processors, walltime, state, and its
  places in the queue and in the running list);
- 16 commands: setting up a cluster, a call's time, a job ending, the guarded steps that
  start or pass over waiting jobs and compute a reservation, and submitting a job;
- an explanation for every field, input, command and non-trivial check, and the promise
  that no cluster is ever over-allocated, proved in the same file.

## How the comparison turned out

316,671 scheduler calls on the three logs, 0 disagreements. With the app answering Batsim itself, 28,467 of 28,467 KTH jobs started at the same time on the same number of processors (Batsim's own output). The local decision time per Batsim call was 23.5 ms at the median and 97.6 ms at p99.

No head job started after the reservation it was first given. The app was also switched from FCFS (version 1) to this version in the middle of three runs, through an ordinary checked upgrade, with 1 to 155 jobs waiting. Every waiting job was kept in order, and the new version served within 9.4 to 9.6 seconds.

## Try it

[`workload-kth-200.json`](workload-kth-200.json) and [`platform.xml`](platform.xml) are
the first 200 jobs of the KTH-SP2 log and a 100-processor cluster in Batsim's formats.
Run Batsim with batsched's `easy_bf_fast` on them for the reference. Install the app (version 1
first, then upgrade one version at a time) and send each Batsim event as commands: a
`begin_call`, an `end_job` per ended job, `settle`, the steps, and a `submit_*` per
new job. Each job's `started_at` is then the reference's start time.
