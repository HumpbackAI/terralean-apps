# TerraLean apps

This repository holds Lean apps that we run on TerraLean, our platform for apps
written as Lean programs. I am publishing them so you can read real apps rather than
toy examples, and so you can install them yourself once TerraLean is open to you.

TerraLean is not open to outside teams yet. Until it is, this repository is for
reading. Each app's README says how it is installed with the tools that exist today.

## Apps

| App | What it is |
| --- | --- |
| [Curvier](apps/curvier/) | A Linear-style issue tracker. It is the tracker we plan our own work in. |

## Examples

| Examples | What they are |
| --- | --- |
| [Cedar policy sets](examples/cedar/) | Six Cedar policy sets ported to TerraLean apps, each checked against Cedar's own decisions request by request. |
| [Batsim schedulers](examples/batsim/) | FCFS and EASY backfilling as one TerraLean app, checked against the batsched schedulers in the Batsim simulator call by call, and switched live mid-run. |

More apps may follow.

## What a TerraLean app is

An app is a Lean value that declares its record types, the commands that change them,
the views that read them, and the decisions each command makes, with a written reason
for each. The platform checks the program before it installs it: it compiles the Lean,
proves the app is well formed, and refuses an app whose elements are not explained.

From that one declaration the platform provides what we used to write by hand around
every app:

- **Permissions.** Every command names the roles that may run it, and the platform
  checks the caller's role and the command's conditions before it writes.
- **History.** Every write is kept, so you can read a record as it was at an earlier
  time and see which command changed it.
- **Audit.** Each write records who made it, with which key and from which tool.
- **An API.** Each command and view is available over HTTP and as a tool on the app's
  MCP endpoint, together with `describe`, `query_records`, `changes` and `explain`.
- **Agent tools.** Agents connect to that MCP endpoint with their own keys and use the
  same commands people do, under the same checks.
- **Live upgrades.** A new version comes with a migration. The platform checks it
  against the installed version and the data, and the old version keeps serving
  until the new one is activated.

## Licence

[Apache-2.0](LICENSE), except material derived from other projects: each example under
[`examples/`](examples/) keeps its upstream licence (Apache-2.0 or MIT) or, where nothing upstream is copied, says so, stated in its README and at
the top of each derived file, with the upstream licence texts in
[`examples/cedar/upstream-licenses/`](examples/cedar/upstream-licenses/).
