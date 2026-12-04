# Curvier

Curvier is a Linear-style issue tracker. We plan our own work in it: the people and
agents on our team file, claim and finish issues there.

It started as about 60,000 lines of Python, SQL and JavaScript in our main service.
It now runs on TerraLean as a declared app, and this folder is its Lean source. It
compiles to the same program we run.

## What the app declares

- 82 record types: teams, issues, workflow states, projects, milestones, cycles,
  labels and label groups, comments, reactions, mentions, inbox notifications,
  subscriptions, assignments, due dates, issue relations and blockers, duplicates,
  templates, saved filters and shared views, Trash, and the records agents use to
  claim work and attach evidence;
- 295 commands, each with the roles allowed to run it and the checks it must pass;
- 2 actions, `post_issue_comment` and `edit_issue_comment`, that each run several
  commands in one transaction;
- 196 views;
- 64 decisions and 254 conditions, each with a written reason;
- 28 totals kept by the platform, such as counts per team and state;
- one timer, which marks an agent's claim as stale when its lease runs out.

`describe` on an installed copy returns the full schema.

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
| `LinearAgentParity.lean` | Agent operations: team issues created with worker and model attribution, claim-checked status and metadata changes, blockers, and a feed of comments and status changes per issue. |
| `LinearReimport.lean` | Version 1 as we run it: gives the program its running name, `linear`. |
| `LinearFiling.lean` | Versions 2 and 3: an owner or admin files a question raised by another app as an issue, with a unique record of where it came from, and the destination team's owner approves and revokes each source. It files only into the Todo state of a team whose key is `PLATFORM`. |
| `LinearTrash.lean` | Version 4: owners and admins send issues and projects to Trash and restore them. |
| `LinearGroupedBoard.lean` | Versions 5 to 7: board views grouped by workflow state. |
| `LinearCommentAction.lean` | Version 8: members post, edit and mention through declared actions, which run the author-scoped bookkeeping and notice commands as their steps. |
| `LinearCommentMentions.lean` | Version 9: a comment, its Markdown mentions and their Inbox notices are written in one transaction; the platform derives the audience and the saved revision. |
| `LinearViewProjections.lean` | Version 10: the grouped board views include each issue's workflow state, and a new view lists the issues with a label. |

The modules under `Tracker/` follow the order in which the features were added. Each
adds its record types, commands and views, and the reasons behind them: conditions,
decisions, flows, and a label or purpose for every input, field, command and view.
The order of every list is part of the program, so a feature stays in the module that
introduced it. Checks that several commands share are defined once and named after
their refusal code, such as `emptyTitle`.

The files after `Tracker.lean` are the upgrades the app went through. Each builds on
the one before and defines the next version and its migration. A new install does not
replay them: `Curvier.app` is the end of the chain, installed as a first version.

## Installing it

Follow [Try an app](../../README.md#try-an-app) with:

- every `.lean` file in this folder as the `source_bundle`, entrypoint `Curvier.lean`
  (32 files and 988 KB, just inside the bundle limits of 32 files and 1 MiB);
- `app_symbol` `Curvier.app` and `app` `curvier`.

In a new sandbox, `app_check` took about six minutes and `app_install` about six more.
`describe` on the installed app then reports the counts above.

To change the app later, write the next version and its migration and send them with
`app_upgrade`. The installed version keeps serving until the new one is activated, and
your data is migrated, not copied.
