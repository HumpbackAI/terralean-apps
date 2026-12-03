# Cedar policy sets as TerraLean apps

These examples are Cedar policy sets ported to TerraLean apps. For each one, we compared
the app's decisions with Cedar's, request by request. They are the ports from our Cedar
benchmark that agreed with Cedar on every request we tried and that pass `app_check`
(compiled, proved well formed, explained, activatable).

| Example | Requests checked against Cedar | Disagreements | Commands | Named conditions |
| --- | --: | --: | --: | --: |
| [Google Drive sharing](gdrive/) | 40,000 | 0 | 5 | 23 |
| [Google Drive sharing with policy templates](gdrive-templates/) | 40,000 | 0 | 5 | 20 |
| [GitHub repository permissions](github/) | 40,000 | 0 | 5 | 73 |
| [GitHub repository permissions with policy templates](github-templates/) | 40,000 | 0 | 5 | 35 |
| [TinyTodo task lists](tinytodo/) | 40,000 | 0 | 9 | 21 |
| [Retail agent tool permissions](tau2-retail/) | 1,000 | 0 | 26 | 48 |

## How a port works

- Every Cedar entity becomes a record of one `entity` type, keyed by its `Type::"id"`
  string, with a field for each attribute the policies read.
- Each `in` or `contains` test becomes a relation record type: a record exists for a
  principal and resource when the test holds. Whoever loads the data writes these records.
  The kernel's expressions have no hierarchy walk and no set values yet.
- Each Cedar action becomes a command whose one check holds when some permit policy
  applies and no forbid policy does, with Cedar's error cases written out as guards. A
  decision is `explain_command` on that command: read only, nothing written.
- The explanation (a purpose, labels, and a named condition with examples for every part
  of every check) is generated from the Cedar policies.

## What was left out

- τ²-Cedar's airline domain also agreed with Cedar on every request, but its port contains a
  condition that can never hold (a guard the port writes for one forbid policy). An
  explained app needs an example where each condition holds, so it is not here yet.
- τ²-Cedar's telecom domain, the Scuffle policies and the Lakekeeper documentation policies
  were ported too. They are not here yet: telecom has requests Cedar cannot build (a floating-point
  number in the context, which the port ignores), and the others are larger and not yet
  explained. Scuffle's policies are also AGPL-3.0.

## Licences

Each example keeps its upstream licence. The upstream policy and schema files are in each
example's `upstream/` folder, unchanged, and the licence and NOTICE files are in
[`upstream-licenses/`](upstream-licenses/). The generated Lean files say what they derive from and
what was changed.
