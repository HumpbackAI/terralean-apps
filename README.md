# TerraLean apps

This repository holds Lean apps that we run on TerraLean, our platform for apps
written as Lean programs. You can read them, and you can install them in a free
sandbox.

## Apps

| App | What it is |
| --- | --- |
| [Curvier](apps/curvier/) | A Linear-style issue tracker. It is the tracker we plan our own work in. |

## Examples

| Examples | What they are |
| --- | --- |
| [Cedar policy sets](examples/cedar/) | Six Cedar policy sets ported to TerraLean apps, each checked against Cedar's own decisions request by request. |
| [Batsim schedulers](examples/batsim/) | FCFS and EASY backfilling as one TerraLean app, checked against the batsched schedulers in the Batsim simulator call by call, and switched live mid-run. |

## What a TerraLean app is

An app is a Lean value that declares its record types, the commands that change them,
the views that read them, and the decisions each command makes, with a written reason
for each. The platform checks the program before it installs it: it compiles the Lean,
proves the app is well formed, and refuses an app whose elements are not explained.

From that one declaration the platform provides:

- **Permissions.** Every command names the roles that may run it, and the platform
  checks the caller's role and the command's conditions before it writes.
- **History.** Every write is kept, so you can read a record as it was at an earlier
  time and see which command changed it.
- **Audit.** Each write records who made it, with which key and from which tool.
- **An API.** Each command and view is a tool on the app's MCP endpoint, together
  with `describe`, `query_records`, `changes` and `explain`.
- **Live upgrades.** A new version comes with a migration. The platform checks it
  against the installed version and the data, and the old version keeps serving
  until the new one is activated.

## Try an app

You need no account. An agent with an MCP client can do all of this.

1. Create a sandbox:

   ```bash
   curl -s -X POST https://agent-cloud.web.app/sandboxes -H 'Content-Type: application/json' -d '{}'
   ```

   The answer has `sandbox_id`, `key`, `expires_at` and `claim_url`. The key is shown
   once. An unclaimed sandbox stops working 24 hours after it is created; to keep it,
   open `claim_url` and sign in, and it becomes your workspace.
2. Connect to the MCP endpoint `https://agent-cloud.web.app/mcp` with the header
   `Authorization: Bearer <key>`. In Claude Code:

   ```bash
   claude mcp add --transport http terralean https://agent-cloud.web.app/mcp --header "Authorization: Bearer <key>"
   ```

3. Call `app_check` with the app's Lean files, its `app_symbol` and `compile: true`.
   A single file goes in `source`; a folder goes in `source_bundle` as
   `{"entrypoint": ..., "files": [{"path": ..., "content": ...}]}`, with paths relative
   to the folder. Each app's README gives its entrypoint and symbol. A large app
   answers `compile.state` `checking` with a `check_id`; call again with the
   `check_id` until it answers.
4. Call `app_install` with the same source, the app's name as `app`, the same
   `app_symbol` and a one-line `note`. Call it again with the same arguments until
   `state` is `installed`.
5. The app's endpoint is `https://agent-cloud.web.app/w/<sandbox_id>/mcp/<app>`. Its
   tools are the app's commands and views; `describe` returns the full schema.

[`/llms.txt`](https://agent-cloud.web.app/llms.txt) is the full guide for agents,
including how to write your own app.

## Licence

[Apache-2.0](LICENSE), except material derived from other projects: each example under
[`examples/`](examples/) keeps its upstream licence (Apache-2.0 or MIT) or, where nothing
upstream is copied, says so, stated in its README and at the top of each derived file,
with the upstream licence texts in
[`examples/cedar/upstream-licenses/`](examples/cedar/upstream-licenses/).
