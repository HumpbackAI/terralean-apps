# Curvier

Curvier is a Linear-style issue tracker. We plan our own work in it: the people and
agents on our team file, claim and finish issues there.

It started as about 60,000 lines of Python, SQL and JavaScript in our main service.
It now runs on TerraLean as a declared app, and this folder is the Lean source of that
app as we run it.

## What the app declares

The version we run declares:

- 79 record types: teams, issues, workflow states, projects, milestones, cycles,
  labels and label groups, comments, reactions, mentions, inbox notifications,
  subscriptions, assignments, due dates, issue relations and blockers, duplicates,
  templates, saved filters and shared views, Trash, and the records agents use to
  claim work and attach evidence;
- 282 commands, each with the roles allowed to run it and the checks it must pass;
- 195 views;
- 64 decisions and 249 conditions, each with a written reason;
- 28 totals kept by the platform, such as counts per team and state;
- one timer, which marks an agent's claim as stale when its lease runs out.

You can count these yourself: `describe` on an installed copy returns the full schema.

## Files

| File | What it holds |
| --- | --- |
| `Curvier.lean` | The entrypoint for a new install. `Curvier.app` is the program we run, named `curvier` and numbered as version 1. |
| `Tracker.lean` | Puts the tracker together: `Curvier.tracker` joins every feature module's record types, totals, commands, views and reasons, in order. |
| `Tracker/Kit.lean` | Two helpers for the labels and purposes every input, field, command and view carries. |
| `Tracker/Board.lean` | The first board. |
| `Tracker/Workspace.lean` | The workspace tracker. |
| `Tracker/Labels.lean` | Comments, labels, the inbox and placements. |
| `Tracker/Reactions.lean` | Reactions and project moves. |
| `Tracker/Cycles.lean` | Due dates, cycles and sub-issues. |
| `Tracker/Assignments.lean` | Assignees, relations and board columns. |
| `Tracker/Filters.lean` | Saved filters and filtered lists. |
| `Tracker/Planning.lean` | Planning items and filtered lists. |
| `Tracker/Templates.lean` | Shared views, cycle completion and templates. |
| `Tracker/Administration.lean` | Team administration. |
| `Tracker/Agents.lean` | Work agents. |
| `Tracker/History.lean` | Parent filters and activity history. |
| `Tracker/Trash.lean` | Trash, work sessions and issue creators. |
| `Tracker/Subscriptions.lean` | Favorites, subscriptions and workflow archive. |
| `Tracker/Rollover.lean` | Relation notes, rollover and contextual views. |
| `Tracker/Conversion.lean` | Planning lists, project conversion and mentions. |
| `Tracker/Activity.lean` | Mention subscriptions and activity notes. |
| `Tracker/Notices.lean` | Assignment notices and label group moves. |
| `Tracker/Blockers.lean` | Blocking relations. |
| `Tracker/Duplicates.lean` | Duplicate paths. |
| `Tracker/DuplicateWorkflow.lean` | Duplicate notes, engagement counts and team keys. |
| `LinearAgentParity.lean` | Adds the agent operations: team issues created with worker and model attribution, claim-checked status and metadata changes, blockers, and a feed of comments and status changes per issue. |
| `LinearReimport.lean` | Gives the program its running name, `linear`, and a version number of its own. |
| `LinearQuestionFiling.lean` | Lets an owner or admin file a question raised by another app as an issue, with a unique record of where it came from. It files only into the Todo state of a team whose key is `PLATFORM`. |
| `LinearFilingGrant.lean` | Lets the destination team's owner approve, and revoke, one source of filed questions. |
| `LinearTrash.lean` | Lets owners and admins send issues and projects to Trash and restore them. |
| `LinearGroupedBoard.lean`, `LinearGroupedBoardRecovery.lean`, `LinearGroupedBoardIndexed.lean` | Add the board views grouped by workflow state. Each later file is one upgrade step. |

The tracker grew one feature at a time, and the modules under `Tracker/` follow that
order. Each one adds its record types, commands and views, and the reasons behind them:
conditions, decisions, flows, and a label or purpose for every input, field, command and
view. The order of every list is part of the program, so a feature stays in the module
that introduced it, and a later change to an earlier command is written into that command
where it is defined. Checks that several commands share are defined once and named after
their refusal code, such as `emptyTitle`; conditions that checks reuse are named after the
condition, such as `editStateAllowed`.

The source uses the platform's ordinary authoring helpers (`fld`, `ref`, `param`,
`bindInput`, `check`, `f`, `str`, `both`, `either` and so on) and plain structure syntax
for everything else. Every value is written out rather than computed: the checker reduces
the program within a fixed work budget, and a long chain of functions that edit an earlier
version does not fit in it.

The files after `Tracker.lean` are the upgrades the app went through on our platform.
Each builds on the one before and defines the app's next version and its migration. A
new install does not replay them: `Curvier.app` is the end of the chain, installed as a
first version.

## Where this source came from

Until now this folder held the tracker as a generated catalog of about 900 KB, the export
of the app as it was declared, written with abbreviations instead of names. The modules
it was first written in had drifted from the program we run, so I could not publish them
as its source. I produced the `Tracker/` modules from the program itself: I converted the
exported program into Lean written with the helpers above, named each record type,
command, view and shared check after itself, split the result by feature in the order
the features were added, and wrote the module descriptions. Nothing in the program
changed.

## How we checked this copy

I ran this folder through `app_check` with `compile: true`:

- with `app_symbol` `LinearPreview.groupedBoardIndexedV7`, it compiles to the same
  program digest as the version we run;
- with `app_symbol` `Curvier.app`, it compiles, is explained, and is activatable, with
  the same program digest as the catalog it replaces.

The check's remaining advice is about the program, not the source: it lists fields that
commands write and nothing reads.

## Installing it

TerraLean is not open to outside teams yet, so you cannot install Curvier today. When
it is, you install it through the platform's MCP tools:

1. `app_check` with this folder as a `source_bundle` (entrypoint `Curvier.lean`),
   `app_symbol` `Curvier.app` and `compile: true`. It returns Lean's errors, or tells
   you the installer would accept the source.
2. `app_install` with the same bundle, `app` `curvier`, `app_symbol` `Curvier.app` and
   a one-line `note`. The server checks and installs it by itself; `app_status` reports
   progress. When it finishes, the app's endpoint is `/w/<workspace>/mcp/curvier`.
3. To change the app later, write the next version and its migration and send them
   with `app_upgrade`. The installed version keeps serving until the new one is
   activated, and your data is migrated, not copied.
