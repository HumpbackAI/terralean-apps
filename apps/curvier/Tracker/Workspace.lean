import Tracker.Board

/-!
# The workspace tracker

The tracker proper: one root per workspace, its teams and their aliases, workflow states,
items (issues, projects, milestones and initiatives) and comments, with the views that list them.
-/

open Memex Memex.KernelApp Memex.KernelAppStd Memex.DerivedTypes

namespace Curvier

/-! Expressions and checks that several commands share. -/

def emptyStatus : Check := check "empty_status" "Enter a status." (fieldIsNot "input.status" "")

def unavailableState : Check :=
  check "unavailable_state" "Choose an active, ordinary workflow state."
    (both (f "s.active") (neg (f "s.system")))

def wrongTrackerRoot : Check :=
  check "wrong_tracker_root" "That team belongs to another tracker." (eq (f "t.root") (f "r.id"))

def deletedTeam : Check := check "deleted_team" "That team has been deleted." (neg (f "t.deleted"))

def issueNumbersExhausted : Check :=
  check "issue_numbers_exhausted" "That team has no more issue numbers."
    (lt (f "t.next_number") (int 2147483647))

def trackerEditActiveIssue : Expr := both (neg (f "i.deleted")) (fieldIs "i.kind" "issue")

def notAnActiveIssue : Check :=
  check "not_an_active_issue" "Choose an issue that has not been deleted." trackerEditActiveIssue

def trackerEditStateAllowed : Expr :=
  either (neg (isSet (f "input.state"))) (both (f "s.active") (neg (f "s.system")))

def invalidWorkflowState : Check :=
  check "invalid_workflow_state" "Choose an active, ordinary workflow state."
    trackerEditStateAllowed

def trackerEditStatusAllowed : Expr :=
  either (neg (isSet (f "input.status"))) (neg (isSet (f "i.team")))

def teamIssueStatus : Check :=
  check "team_issue_status" "Choose a workflow state to change the status of a team issue."
    trackerEditStatusAllowed

def workflowArchiveDestinationAvailable : Expr :=
  either (neg (isSet (f "s.archive_pending"))) (eq (f "i.state") (f "s.id"))

def workflowStateArchiving : Check :=
  check "workflow_state_archiving" "Choose another destination while this state is being archived."
    workflowArchiveDestinationAvailable

def duplicateStatusChangeRequested : Expr :=
  either (isSet (f "input.state")) (isSet (f "input.status"))

def duplicateAllowsOrdinaryEdit : Expr :=
  either (neg (isSet (f "i.duplicate_canonical"))) (neg duplicateStatusChangeRequested)

def duplicateWorkflowTransitionRequired : Check :=
  check "duplicate_workflow_transition_required"
    "Resolve the duplicate and change its workflow in the same checked command."
    duplicateAllowsOrdinaryEdit

namespace Workspace

/-! ## Record types -/

def trackerRoot : RecordType where
  id := "tracker_root"
  fields := [fld "next_position" .int true, fld "board_backlog_count" .int true,
    fld "board_todo_count" .int true, fld "board_in_progress_count" .int true,
    fld "board_in_review_count" .int true, fld "board_done_count" .int true,
    fld "board_canceled_count" .int true, fld "board_other_count" .int true,
    fld "mention_sequence" .int, fld "activity_sequence" .int, fld "blocker_graph_link" .uuid,
    fld "blocker_graph_revision" .int, fld "discussed_issue_count" .int true]

def trackerTeam : RecordType where
  id := "tracker_team"
  fields := [ref "root" "tracker_root", fld "key" .str true, fld "name" .str true,
    fld "next_number" .int true, fld "position" .int true, fld "workflow_revision" .int true,
    fld "default_state" .uuid, fld "deleted" .bool, fld "workflow_state_count" .int true,
    fld "default_started_state" .uuid, fld "default_completed_state" .uuid,
    fld "default_canceled_state" .uuid, fld "created_at" .timestamp,
    ref "archive_pending" "tracker_workflow_archive_request" false, fld "key_revision" .int]
  uniques := [["key"]]
  queryable := ["root", "name", "key", "created_at"]

def trackerTeamAlias : RecordType where
  id := "tracker_team_alias"
  fields := [ref "team" "tracker_team", fld "key" .str true]
  uniques := [["key"]]
  queryable := ["key"]

def trackerState : RecordType where
  id := "tracker_state"
  fields := [ref "team" "tracker_team", fld "key" .str true, fld "name" .str true,
    choice "category" ["triage", "backlog", "unstarted", "started", "completed", "canceled"],
    fld "position" .int true, fld "active" .bool true, fld "system" .bool true,
    fld "status" .str true, fld "color" .str, fld "description" .markdown,
    fld "issue_count" .int true, fld "retained_issue_count" .int true,
    ref "replaced_by" "tracker_state" false,
    ref "archive_pending" "tracker_workflow_archive_request" false]
  uniques := [["team", "key"]]

def trackerItem : RecordType where
  id := "tracker_item"
  fields := [ref "root" "tracker_root",
    choice "kind" ["issue", "project", "milestone", "initiative"], fld "title" .str true,
    fld "description" .markdown true, fld "status" .str true, fld "priority" .int true,
    ref "team" "tracker_team" false, ref "state" "tracker_state" false, fld "team_key" .str,
    fld "number" .int, fld "identifier" .str, fld "position" .int true,
    fld "legacy_revision" .int true, fld "created_at" .timestamp true,
    fld "updated_at" .timestamp true, fld "parent_id" .uuid, fld "external_key" .str,
    fld "metadata" .text true, fld "deleted" .bool true,
    { id := "labels", kind := .link, reference := some "tracker_label" }, fld "due_day" .int,
    fld "subissue_parent_count" .int true, ref "template_id" "tracker_issue_template" false,
    fld "template_revision" .int, fld "assignee_id" .uuid, fld "cycle_id" .uuid,
    fld "open_blocker_count" .int true, ref "agent_session" "tracker_agent_session" false,
    fld "active_agent_sessions" .int true, fld "agent_worker" .str, fld "agent_metadata" .text,
    fld "subissue_parent_node_count" .int true, fld "cycle_added_at" .timestamp,
    fld "creator_id" .uuid, fld "creator_on_creation" .bool,
    ref "conversion_source" "tracker_item" false, fld "active_outgoing_blockers" .int true,
    fld "active_incoming_blockers" .int true, fld "retained_outgoing_relations" .int true,
    fld "duplicate_canonical" .uuid, fld "live_comment_count" .int true,
    fld "live_reply_count" .int true, fld "active_incoming_relation_count" .int true,
    fld "active_outgoing_relation_count" .int true]
  uniques := [["position"]]
  queryable := ["team", "team_key", "number", "position", "parent_id", "external_key",
    "assignee_id", "cycle_id", "open_blocker_count", "active_agent_sessions", "agent_worker",
    "status", "created_at", "updated_at", "identifier", "title", "subissue_parent_node_count",
    "cycle_added_at", "creator_id", "state", "live_comment_count", "live_reply_count",
    "active_incoming_relation_count", "active_outgoing_relation_count"]

def trackerComment : RecordType where
  id := "tracker_comment"
  fields := [ref "item" "tracker_item", fld "body" .markdown, fld "position" .int true,
    fld "legacy_revision" .int true, fld "author_id" .uuid true, fld "created_at" .timestamp true,
    fld "updated_at" .timestamp true, fld "edited_at" .timestamp, fld "deleted_at" .timestamp,
    fld "parent_id" .uuid, fld "deleted" .bool true]

def trackerArchivePiece : RecordType where
  id := "tracker_archive_piece"
  fields := [fld "file" .str true, fld "part" .int true, fld "content" .text true]
  uniques := [["file", "part"]]

def types : List RecordType := [
  trackerRoot, trackerTeam, trackerTeamAlias, trackerState, trackerItem, trackerComment,
  trackerArchivePiece]

/-! ## Counts -/

def rollups : List RelationRollup := [
  rollup "tracker_state_issue_count" "tracker_state" "issue_count" "tracker_item" "state" .count
    (filter := some (both (neg (f "deleted")) (fieldIs "kind" "issue")))]

/-! ## Commands -/

def trackerCreateIssue : Command where
  name := "tracker_create_issue"
  params := [refParam "root" "tracker_root", param "title" .str,
    param "description" .markdown false, param "priority" .int false, param "status" .str false]
  bindings := [bindInput "r" "tracker_root" "root"]
  checks := [emptyTitle, invalidPriority, emptyStatus]
  effects := [.update "r" [("next_position", plus "r.next_position" (int 1))],
    .create "i" "tracker_item" [("root", f "r.id"), ("kind", str "issue"),
      ("title", f "input.title"),
      ("description", .ite (isSet (f "input.description")) (f "input.description") (str "")),
      ("priority", .ite (isSet (f "input.priority")) (f "input.priority") (int 0)),
      ("position", f "r.next_position"), ("legacy_revision", int 1), ("metadata", str emptyObject),
      ("deleted", .lit (.bool false)), ("created_at", f "now"), ("updated_at", f "now"),
      ("status", .ite (isSet (f "input.status")) (f "input.status") (str "backlog"))]]

def trackerCreateTeamIssue : Command where
  name := "tracker_create_team_issue"
  params := [refParam "root" "tracker_root", param "title" .str,
    param "description" .markdown false, param "priority" .int false,
    refParam "state" "tracker_state"]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "s" "tracker_state" "state",
    bindField "t" "tracker_team" "s" "team"]
  checks := [emptyTitle, invalidPriority, unavailableState, wrongTrackerRoot, deletedTeam,
    issueNumbersExhausted]
  effects := [.update "r" [("next_position", plus "r.next_position" (int 1))],
    .update "t" [("next_number", plus "t.next_number" (int 1))],
    .create "i" "tracker_item" [("root", f "r.id"), ("kind", str "issue"),
      ("title", f "input.title"),
      ("description", .ite (isSet (f "input.description")) (f "input.description") (str "")),
      ("priority", .ite (isSet (f "input.priority")) (f "input.priority") (int 0)),
      ("position", f "r.next_position"), ("legacy_revision", int 1), ("metadata", str emptyObject),
      ("deleted", .lit (.bool false)), ("created_at", f "now"), ("updated_at", f "now"),
      ("team", f "t.id"), ("team_key", f "t.key"), ("number", f "t.next_number"),
      ("state", f "s.id"), ("status", f "s.status")]]

def trackerEditIssue : Command where
  name := "tracker_edit_issue"
  params := [refParam "item" "tracker_item", param "title" .str false,
    param "description" .markdown false, param "priority" .int false,
    refParam "state" "tracker_state" false, param "status" .str false]
  bindings := [bindInput "i" "tracker_item" "item",
    bindInput "s" "tracker_state" "state" (optional := true)]
  checks := [emptyTitle, invalidPriority, emptyStatus, notAnActiveIssue, wrongTeam,
    invalidWorkflowState, teamIssueStatus, workflowStateArchiving,
    duplicateWorkflowTransitionRequired]
  effects := [
    .update "i" [("title", .ite (isSet (f "input.title")) (f "input.title") (f "i.title")),
      ("description", .ite (isSet (f "input.description")) (f "input.description")
          (f "i.description")),
      ("priority", .ite (isSet (f "input.priority")) (f "input.priority") (f "i.priority")),
      ("state", .ite (isSet (f "input.state")) (f "s.id") (f "i.state")),
      ("status", .ite (isSet (f "input.state")) (f "s.status")
          (.ite (isSet (f "input.status")) (f "input.status") (f "i.status"))),
      ("updated_at", f "now")]]

def commands : List Command := [trackerCreateIssue, trackerCreateTeamIssue, trackerEditIssue]

/-! ## Views -/

def trackerTeamsView : View where
  name := "tracker_teams"
  root := "tracker_root"
  member := "tracker_team"
  relation := "root"
  select := neg (f "member.deleted")
  reason := str "team"
  sort := [{ field := "position" }]

def trackerStatesView : View where
  name := "tracker_states"
  root := "tracker_team"
  member := "tracker_state"
  relation := "team"
  reason := f "member.category"
  sort := [{ field := "position" }]

def trackerIssuesView : View where
  name := "tracker_issues"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (neg (f "member.deleted")) (fieldIs "member.kind" "issue")
  reason := str "issue"
  sort := [{ field := "position" }]

def trackerProjectsView : View where
  name := "tracker_projects"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (neg (f "member.deleted")) (fieldIs "member.kind" "project")
  reason := str "project"
  sort := [{ field := "position" }]

def trackerMilestonesView : View where
  name := "tracker_milestones"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (neg (f "member.deleted")) (fieldIs "member.kind" "milestone")
  reason := str "milestone"
  sort := [{ field := "position" }]

def trackerInitiativesView : View where
  name := "tracker_initiatives"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (neg (f "member.deleted")) (fieldIs "member.kind" "initiative")
  reason := str "initiative"
  sort := [{ field := "position" }]

def trackerTeamIssuesView : View where
  name := "tracker_team_issues"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (neg (f "member.deleted")) (fieldIs "member.kind" "issue")
  reason := str "team issue"
  sort := [{ field := "position" }]

def trackerStateIssuesView : View where
  name := "tracker_state_issues"
  root := "tracker_state"
  member := "tracker_item"
  relation := "state"
  select := both (neg (f "member.deleted")) (fieldIs "member.kind" "issue")
  reason := str "column issue"
  sort := [{ field := "position", descending := true }]

def trackerCommentsView : View where
  name := "tracker_comments"
  root := "tracker_item"
  member := "tracker_comment"
  relation := "item"
  select := neg (f "member.deleted")
  reason := str "comment"
  sort := [{ field := "position" }]

def trackerCommentThreadView : View where
  name := "tracker_comment_thread"
  root := "tracker_item"
  member := "tracker_comment"
  relation := "item"
  reason := str "comment"
  sort := [{ field := "position" }]

def views : List View := [
  trackerTeamsView, trackerStatesView, trackerIssuesView, trackerProjectsView,
  trackerMilestonesView, trackerInitiativesView, trackerTeamIssuesView, trackerStateIssuesView,
  trackerCommentsView, trackerCommentThreadView]

/-! ## Conditions -/

def conditions : List Condition := [
  { id := "status_supplied"
    meaning := "A status value is present when the caller provides any text, including empty text."
    holds := .expr (isSet (f "input.status"))
    examples := [{ env := [("input.status", .str "backlog")], holds := true },
        { env := [], holds := false }]
    question := "Did the caller provide a status value, counting empty text as provided?" },
  { id := "ordinary_workflow_state"
    meaning := "The workflow state is active and available for ordinary issue edits."
    holds := .expr (both (f "s.active") (neg (f "s.system")))
    examples := [{ env := [("s.active", .bool true), ("s.system", .bool false)], holds := true },
        { env := [("s.active", .bool true), ("s.system", .bool true)], holds := false }] },
  { id := "tracker_edit_state_allowed"
    meaning := "A requested state is active and available for ordinary issue edits."
    holds := .expr trackerEditStateAllowed
    examples := [{ env := [], holds := true },
        { env := [("input.state", .str "state"), ("s.active", .bool true), ("s.system", .bool true)]
          holds := false }] },
  { id := "tracker_edit_status_allowed"
    meaning := "Only a teamless issue accepts a direct status change."
    holds := .expr trackerEditStatusAllowed
    examples := [{ env := [("input.status", .str "done")], holds := true },
        { env := [("input.status", .str "done"), ("i.team", .str "T")], holds := false }] },
  { id := "tracker_edit_active_issue"
    meaning := "The record is an issue that has not been deleted."
    holds := .expr trackerEditActiveIssue
    examples := [{ env := [("i.kind", .str "issue"), ("i.deleted", .bool false)], holds := true },
        { env := [("i.kind", .str "issue"), ("i.deleted", .bool true)], holds := false }] }]

/-! ## Decisions -/

def decisions : List AppDecision := [
  { id := "tracker_create_issue_description"
    question := "Which description should the issue store?"
    purpose := "Allow the caller to set the issue description when supplied."
    command := "tracker_create_issue"
    decides := .value "i" "description"
    outcomes := [
        { name := "Use supplied description"
          when := .cond "description_supplied"
          value := some (f "input.description") }]
    otherwise := { name := "Start with an empty description", value := some (str "") } },
  { id := "tracker_create_issue_priority"
    question := "Which priority should the issue store?"
    purpose := "Allow the caller to set the issue priority when supplied."
    command := "tracker_create_issue"
    decides := .value "i" "priority"
    outcomes := [
        { name := "Use supplied priority"
          when := .cond "priority_supplied"
          value := some (f "input.priority") }]
    otherwise := { name := "Start with no priority", value := some (int 0) } },
  { id := "tracker_create_issue_status"
    question := "Which status should the issue store?"
    purpose := "Allow the caller to set the issue status when supplied."
    command := "tracker_create_issue"
    decides := .value "i" "status"
    outcomes := [
        { name := "Use supplied status"
          when := .cond "status_supplied"
          value := some (f "input.status") }]
    otherwise := { name := "Start in the backlog", value := some (str "backlog") } },
  { id := "tracker_create_team_issue_description"
    question := "Which description should the issue store?"
    purpose := "Allow the caller to set the issue description when supplied."
    command := "tracker_create_team_issue"
    decides := .value "i" "description"
    outcomes := [
        { name := "Use supplied description"
          when := .cond "description_supplied"
          value := some (f "input.description") }]
    otherwise := { name := "Start with an empty description", value := some (str "") } },
  { id := "tracker_create_team_issue_priority"
    question := "Which priority should the issue store?"
    purpose := "Allow the caller to set the issue priority when supplied."
    command := "tracker_create_team_issue"
    decides := .value "i" "priority"
    outcomes := [
        { name := "Use supplied priority"
          when := .cond "priority_supplied"
          value := some (f "input.priority") }]
    otherwise := { name := "Start with no priority", value := some (int 0) } },
  { id := "tracker_edit_issue_title"
    question := "Which source does the title choice select when empty text counts as supplied?"
    purpose := "Use the supplied title, even when empty, or keep the stored title if omitted, with a separate check that rejects empty titles."
    command := "tracker_edit_issue"
    decides := .value "i" "title"
    outcomes := [
        { name := "Use supplied title"
          when := .cond "title_supplied"
          value := some (f "input.title") }]
    otherwise := { name := "Keep the current title", value := some (f "i.title") } },
  { id := "tracker_edit_issue_description"
    question := "Which description should the issue store?"
    purpose := "A supplied empty description clears the existing text, and omitting the description keeps the existing text."
    command := "tracker_edit_issue"
    decides := .value "i" "description"
    outcomes := [
        { name := "Use supplied description"
          when := .cond "description_supplied"
          value := some (f "input.description") }]
    otherwise := { name := "Keep the current description", value := some (f "i.description") } },
  { id := "tracker_edit_issue_priority"
    question := "Which priority should the issue store?"
    purpose := "A supplied priority of zero clears the priority, and omitting the priority keeps its current value."
    command := "tracker_edit_issue"
    decides := .value "i" "priority"
    outcomes := [
        { name := "Use supplied priority"
          when := .cond "priority_supplied"
          value := some (f "input.priority") }]
    otherwise := { name := "Keep the current priority", value := some (f "i.priority") } },
  { id := "tracker_edit_issue_state"
    question := "Which workflow state should the issue store?"
    purpose := "Allow the caller to set the issue workflow state when supplied."
    command := "tracker_edit_issue"
    decides := .value "i" "state"
    outcomes := [
        { name := "Use supplied workflow state"
          when := .cond "state_supplied"
          value := some (f "s.id") }]
    otherwise := { name := "Keep the current workflow state", value := some (f "i.state") } },
  { id := "tracker_edit_issue_status"
    question := "Which compatibility status should the issue store?"
    purpose := "Select the supplied workflow state's status first, then the supplied teamless status, and keep the stored status when both inputs are missing."
    command := "tracker_edit_issue"
    decides := .value "i" "status"
    outcomes := [
        { name := "Use the selected workflow state's status"
          when := .cond "state_supplied"
          value := some (f "s.status") },
        { name := "Use the supplied teamless status"
          when := .cond "status_supplied"
          value := some (f "input.status") }]
    otherwise := { name := "Keep the current status", value := some (f "i.status") } }]

/-! ## Labels and purposes -/

def notes : List Note := [
  label (.field "tracker_root" "next_position") "Next tracker position" "positions",
  label (.field "tracker_team" "root") "Tracker",
  label (.field "tracker_team" "key") "Current team key",
  label (.field "tracker_team" "name") "Team name",
  label (.field "tracker_team" "next_number") "Next issue number" "issue numbers",
  label (.field "tracker_team" "position") "Team position" "positions",
  label (.field "tracker_team" "workflow_revision") "Imported workflow revision" "revisions",
  label (.field "tracker_team" "default_state") "Default workflow state",
  label (.field "tracker_team" "deleted") "Deleted team",
  label (.field "tracker_team_alias" "team") "Team holding this key",
  label (.field "tracker_team_alias" "key") "Retained team key",
  label (.field "tracker_state" "team") "Team",
  label (.field "tracker_state" "key") "Workflow state key",
  label (.field "tracker_state" "name") "Workflow state name",
  label (.field "tracker_state" "category") "Workflow category",
  label (.field "tracker_state" "position") "Workflow position" "positions",
  label (.field "tracker_state" "active") "Active workflow state",
  label (.field "tracker_state" "system") "Reserved workflow state",
  label (.field "tracker_state" "status") "Compatibility status",
  label (.field "tracker_state" "color") "Workflow color",
  label (.field "tracker_state" "description") "Workflow description",
  label (.field "tracker_state" "issue_count") "Active issues in this state" "issues",
  label (.field "tracker_item" "root") "Tracker",
  label (.field "tracker_item" "kind") "Item kind",
  label (.field "tracker_item" "title") "Title",
  label (.field "tracker_item" "description") "Description",
  label (.field "tracker_item" "status") "Compatibility status",
  label (.field "tracker_item" "priority") "Priority" "priority levels",
  label (.field "tracker_item" "team") "Team",
  label (.field "tracker_item" "state") "Workflow state",
  label (.field "tracker_item" "team_key") "Current team key",
  label (.field "tracker_item" "number") "Issue number" "issue numbers",
  label (.field "tracker_item" "identifier") "Original issue identifier",
  label (.field "tracker_item" "position") "Tracker position" "positions",
  label (.field "tracker_item" "legacy_revision") "Original revision" "revisions",
  label (.field "tracker_item" "created_at") "Created at" "microseconds",
  label (.field "tracker_item" "updated_at") "Updated at" "microseconds",
  label (.field "tracker_item" "parent_id") "Parent item identifier",
  label (.field "tracker_item" "external_key") "External identifier",
  label (.field "tracker_item" "metadata") "Item metadata as JSON",
  label (.field "tracker_item" "deleted") "Deleted item",
  label (.field "tracker_comment" "item") "Parent tracker item",
  label (.field "tracker_comment" "body") "Comment text",
  label (.field "tracker_comment" "position") "Comment position" "positions",
  label (.field "tracker_comment" "legacy_revision") "Original revision" "revisions",
  label (.field "tracker_comment" "author_id") "Author identifier",
  label (.field "tracker_comment" "created_at") "Created at" "microseconds",
  label (.field "tracker_comment" "updated_at") "Updated at" "microseconds",
  label (.field "tracker_comment" "edited_at") "Edited at" "microseconds",
  label (.field "tracker_comment" "deleted_at") "Deleted at" "microseconds",
  label (.field "tracker_comment" "parent_id") "Parent comment identifier",
  label (.field "tracker_comment" "deleted") "Deleted comment",
  label (.field "tracker_archive_piece" "file") "Source archive path",
  label (.field "tracker_archive_piece" "part") "Archive piece number" "parts",
  label (.field "tracker_archive_piece" "content") "Encoded archive bytes",
  label (.input "tracker_create_issue" "root") "Tracker",
  label (.input "tracker_create_issue" "title") "Issue title",
  label (.input "tracker_create_issue" "description") "Issue description",
  label (.input "tracker_create_issue" "priority") "Issue priority" "priority levels",
  label (.input "tracker_create_team_issue" "root") "Tracker",
  label (.input "tracker_create_team_issue" "title") "Issue title",
  label (.input "tracker_create_team_issue" "description") "Issue description",
  label (.input "tracker_create_team_issue" "priority") "Issue priority" "priority levels",
  label (.input "tracker_create_issue" "status") "Issue status",
  label (.input "tracker_create_team_issue" "state") "Workflow state",
  label (.input "tracker_edit_issue" "item") "Issue",
  label (.input "tracker_edit_issue" "title") "Issue title",
  label (.input "tracker_edit_issue" "description") "Issue description",
  label (.input "tracker_edit_issue" "priority") "Issue priority" "priority levels",
  label (.input "tracker_edit_issue" "state") "Destination workflow state",
  label (.input "tracker_edit_issue" "status") "Teamless issue status",
  purpose (.command "tracker_create_issue") "Create an issue in the workspace's unassigned queue.",
  { subject := .command "tracker_create_team_issue"
    purpose := "Create an issue in a team workflow and assign its next issue number." },
  { subject := .command "tracker_edit_issue"
    purpose := "Edit an active issue and keep its workflow binding consistent." },
  purpose (.total "tracker_state" "issue_count") "Count the active issues in a workflow column.",
  purpose (.view "tracker_teams") "Show active teams in tracker order.",
  { subject := .view "tracker_states"
    purpose := "Read the team's retained workflow states in their configured positions." },
  purpose (.view "tracker_issues") "Read active workspace issues in tracker order.",
  purpose (.view "tracker_projects") "Read active projects in tracker order.",
  purpose (.view "tracker_milestones") "Read active milestones in tracker order.",
  purpose (.view "tracker_initiatives") "Read active initiatives in tracker order.",
  purpose (.view "tracker_team_issues") "Read active team issues in tracker order.",
  purpose (.view "tracker_state_issues") "Read the newest active issues in a workflow column first.",
  purpose (.view "tracker_comments") "Read an item's surviving comments in discussion order.",
  { subject := .view "tracker_comment_thread"
    purpose := "Read comments and retain a placeholder for each deleted parent." }]

/-! ## Actors -/

def actors : List Actor := [
  { id := "tracker_member"
    name := "Tracker member"
    kind := .person
    calls := ["tracker_create_issue", "tracker_create_team_issue", "tracker_edit_issue",
        "tracker_add_comment", "tracker_edit_comment", "tracker_delete_comment",
        "tracker_create_label", "tracker_edit_label", "tracker_archive_label",
        "tracker_start_labels", "tracker_touch_labels", "tracker_apply_label",
        "tracker_remove_label", "tracker_record_label_receipt", "tracker_seed_inbox",
        "tracker_seed_inbox_entry", "tracker_edit_inbox_entry", "tracker_seed_placement",
        "tracker_add_inherited_project_placement", "tracker_create_child_issue",
        "tracker_create_team_child_issue", "tracker_seed_comment_reaction",
        "tracker_start_comment_reactions", "tracker_create_comment_reaction",
        "tracker_toggle_comment_reaction", "tracker_record_reaction_receipt", "tracker_move_issue",
        "tracker_create_placement_v4", "tracker_change_placement_v4",
        "tracker_create_placement_pair_v4", "tracker_change_placement_pair_v4",
        "tracker_record_project_move_receipt", "tracker_create_due_date", "tracker_change_due_date",
        "tracker_record_due_date_receipt", "tracker_create_cycle_settings",
        "tracker_edit_cycle_settings", "tracker_create_cycle", "tracker_assign_cycle",
        "tracker_change_cycle_assignment", "tracker_record_cycle_schedule_receipt",
        "tracker_sync_due_day", "tracker_register_issue_node", "tracker_attach_new_issue_node",
        "tracker_reparent_issue_node", "tracker_detach_issue_node",
        "tracker_record_subissue_receipt", "tracker_start_issue_tree",
        "tracker_seed_root_issue_node", "tracker_seed_child_issue_node", "tracker_seal_issue_tree",
        "tracker_start_issue_properties", "tracker_finish_issue_properties", "tracker_seed_member",
        "tracker_seed_issue_assignment", "tracker_create_issue_assignment",
        "tracker_set_issue_assignment", "tracker_clear_issue_assignment",
        "tracker_start_issue_relations", "tracker_seed_issue_relation",
        "tracker_seal_issue_relations", "tracker_create_issue_relation",
        "tracker_remove_issue_relation", "tracker_restore_issue_relation",
        "tracker_create_saved_issue_filter", "tracker_update_saved_issue_filter",
        "tracker_delete_saved_issue_filter", "tracker_create_planning_item",
        "tracker_edit_planning_item", "tracker_edit_cycle_details",
        "tracker_restore_saved_issue_filter", "tracker_create_shared_view",
        "tracker_update_shared_view", "tracker_delete_shared_view",
        "tracker_record_cycle_completion", "tracker_roll_cycle_issue", "tracker_finish_cycle",
        "tracker_create_issue_template", "tracker_update_issue_template",
        "tracker_create_template_issue", "tracker_create_team_template_issue",
        "tracker_create_template_child_issue", "tracker_create_team_template_child_issue",
        "tracker_create_team_with_states", "tracker_publish_team_with_default",
        "tracker_create_label_group", "tracker_create_grouped_label", "tracker_first_grouped_label",
        "tracker_select_grouped_label", "tracker_replace_grouped_label",
        "tracker_clear_grouped_label", "tracker_create_workflow_state",
        "tracker_edit_workflow_state", "tracker_set_workflow_default",
        "tracker_sync_issue_assignee", "tracker_sync_issue_cycle",
        "tracker_create_structured_shared_view", "tracker_update_structured_shared_view",
        "tracker_set_workflow_state_position", "tracker_check_cycle_replenishment_window",
        "tracker_register_issue_node_with_parent_filter",
        "tracker_attach_new_issue_node_with_parent_filter",
        "tracker_reparent_issue_node_with_parent_filter",
        "tracker_detach_issue_node_with_parent_filter", "tracker_seed_parent_filter_link",
        "tracker_sync_subissue_parent", "tracker_confirm_parent_filter",
        "tracker_remove_blocking_relation", "tracker_delete_issue_template",
        "tracker_restore_issue_template", "tracker_seed_archived_issue", "tracker_restore_archive",
        "tracker_restore_archive_with_node", "tracker_delete_issue_to_trash",
        "tracker_delete_restored_issue", "tracker_restore_after_live_deletion",
        "tracker_administrator_end_work", "tracker_sync_cycle_added_date",
        "tracker_apply_label_with_activity", "tracker_remove_label_with_activity",
        "tracker_first_grouped_label_with_activity", "tracker_select_grouped_label_with_activity",
        "tracker_replace_grouped_label_with_activity", "tracker_clear_grouped_label_with_activity",
        "tracker_create_issue_with_creator", "tracker_create_team_issue_with_creator",
        "tracker_create_child_issue_with_creator", "tracker_create_team_child_issue_with_creator",
        "tracker_create_template_issue_with_creator",
        "tracker_create_team_template_issue_with_creator",
        "tracker_create_template_child_issue_with_creator",
        "tracker_create_team_template_child_issue_with_creator", "tracker_seed_issue_creator",
        "tracker_create_view_favorite", "tracker_update_view_favorite",
        "tracker_start_issue_subscription", "tracker_set_issue_subscription",
        "tracker_set_started_default", "tracker_set_completed_default",
        "tracker_set_canceled_default", "tracker_restore_team_created_at",
        "tracker_plan_workflow_archive", "tracker_repoint_workflow_issue",
        "tracker_archive_workflow_state", "tracker_create_issue_relation_with_note",
        "tracker_remove_issue_relation_with_note", "tracker_restore_issue_relation_with_note",
        "tracker_remove_blocking_relation_with_note", "tracker_record_ended_cycle_completion",
        "tracker_begin_cycle_rollover", "tracker_advance_cycle_rollover",
        "tracker_finish_cycle_rollover", "tracker_begin_ended_cycle_rollover",
        "tracker_begin_workflow_archive", "tracker_advance_workflow_archive",
        "tracker_finish_workflow_archive", "tracker_create_contextual_issue_view",
        "tracker_update_contextual_issue_view", "tracker_clear_issue_view_context",
        "tracker_create_planning_list_view", "tracker_update_planning_list_view",
        "tracker_create_converted_project", "tracker_place_converted_issue",
        "tracker_place_attached_converted_issue", "tracker_retire_converted_placement",
        "tracker_retire_converted_placement_pair", "tracker_resolve_comment_mention",
        "tracker_record_comment_mention_write", "tracker_start_mention_sequence",
        "tracker_deliver_mention_existing_inbox_existing_subscription",
        "tracker_deliver_mention_existing_inbox_new_subscription",
        "tracker_deliver_mention_new_inbox_existing_subscription",
        "tracker_deliver_mention_new_inbox_new_subscription",
        "tracker_deliver_mention_existing_inbox_existing_subscription_keep",
        "tracker_deliver_mention_new_inbox_existing_subscription_keep",
        "tracker_deliver_mention_existing_inbox_new_subscription_copied",
        "tracker_deliver_mention_new_inbox_new_subscription_copied",
        "tracker_start_activity_sequence", "tracker_post_activity_note",
        "tracker_deliver_activity_mention_existing_inbox_existing_subscription",
        "tracker_deliver_activity_mention_existing_inbox_new_subscription",
        "tracker_deliver_activity_mention_existing_inbox_existing_subscription_keep",
        "tracker_deliver_activity_mention_existing_inbox_new_subscription_copied",
        "tracker_deliver_activity_mention_new_inbox_existing_subscription",
        "tracker_deliver_activity_mention_new_inbox_new_subscription",
        "tracker_deliver_activity_mention_new_inbox_existing_subscription_keep",
        "tracker_deliver_activity_mention_new_inbox_new_subscription_copied",
        "tracker_subscribe_commenter_note_resume", "tracker_subscribe_commenter_note_start",
        "tracker_subscribe_commenter_thread_resume", "tracker_subscribe_commenter_thread_start",
        "tracker_record_assignment_delivery", "tracker_notify_assignment_existing",
        "tracker_notify_assignment_new", "tracker_subscribe_assignee_resume",
        "tracker_subscribe_assignee_start", "tracker_begin_label_group_attach",
        "tracker_begin_label_group_transfer", "tracker_begin_label_group_detach",
        "tracker_refuse_label_group_attach", "tracker_refuse_label_group_transfer",
        "tracker_refuse_label_group_detach", "tracker_stage_label_group_move",
        "tracker_advance_label_group_attach", "tracker_advance_label_group_transfer",
        "tracker_advance_label_group_detach", "tracker_advance_label_group_attach_existing",
        "tracker_advance_label_group_transfer_existing", "tracker_finish_label_group_attach",
        "tracker_finish_label_group_transfer", "tracker_finish_label_group_detach",
        "tracker_begin_blocker_check", "tracker_begin_blocker_check_reverse",
        "tracker_add_blocker_check_vertex", "tracker_account_blocker_check_edge",
        "tracker_account_blocker_check_edge_reverse", "tracker_close_blocker_check_vertex",
        "tracker_close_blocker_check_vertex_reverse", "tracker_decline_blocker_check",
        "tracker_create_checked_blocker", "tracker_create_checked_blocker_with_note",
        "tracker_restore_checked_blocker", "tracker_restore_checked_blocker_with_note",
        "tracker_create_duplicate_graph", "tracker_register_path_node",
        "tracker_begin_duplicate_path", "tracker_follow_duplicate_path",
        "tracker_create_duplicate_path", "tracker_restore_duplicate_path",
        "tracker_remove_duplicate_path", "tracker_remove_duplicate_path_teamless",
        "tracker_remove_duplicate_path_keep_state", "tracker_remove_duplicate_with_replacement",
        "tracker_remove_duplicate_with_default", "tracker_record_duplicate_relation_receipt",
        "tracker_create_duplicate_path_with_note", "tracker_restore_duplicate_path_with_note",
        "tracker_remove_duplicate_path_with_note",
        "tracker_remove_duplicate_path_teamless_with_note",
        "tracker_remove_duplicate_path_keep_state_with_note",
        "tracker_remove_duplicate_with_replacement_with_note",
        "tracker_remove_duplicate_with_default_with_note", "tracker_resolve_duplicate_workflow",
        "tracker_resolve_duplicate_workflow_teamless",
        "tracker_resolve_duplicate_workflow_with_note",
        "tracker_resolve_duplicate_workflow_teamless_with_note", "tracker_rename_team_key",
        "tracker_restore_team_key"]
    reads := [("tracker_item", "title"), ("tracker_item", "number"), ("tracker_item", "state"),
        ("tracker_member", "user_id"), ("tracker_issue_assignment", "assignee_id"),
        ("tracker_issue_assignment", "revision")] }]

/-! ## Flows -/

def flows : List Flow := [
  { id := "create_workspace_issue"
    name := "Create a teamless issue"
    sentence := "A tracker member records an issue in the workspace queue."
    main := false
    starts := .actor "tracker_member"
    ends := [.field "tracker_item" "position"]
    decisions := ["tracker_create_issue_description", "tracker_create_issue_priority",
        "tracker_create_issue_status"] },
  { id := "create_numbered_issue"
    name := "Create a numbered issue"
    sentence := "A tracker member creates a numbered issue in a team's workflow."
    starts := .actor "tracker_member"
    ends := [.field "tracker_item" "number"]
    decisions := ["tracker_create_team_issue_description", "tracker_create_team_issue_priority"] },
  { id := "edit_tracker_issue"
    name := "Edit a tracker issue"
    sentence := "A tracker member updates the issue contents or its workflow state."
    starts := .actor "tracker_member"
    ends := [.field "tracker_item" "title", .field "tracker_item" "state"]
    decisions := ["tracker_edit_issue_title", "tracker_edit_issue_description",
        "tracker_edit_issue_priority", "tracker_edit_issue_state", "tracker_edit_issue_status"] },
  { id := "add_issue"
    name := "Create an issue"
    sentence := "A planner creates a numbered issue in a workflow column."
    main := false
    starts := .actor "planner"
    ends := [.field "issue" "number"]
    decisions := ["create_issue_description", "create_issue_priority"] },
  { id := "change_issue"
    name := "Update an issue"
    sentence := "A planner edits an issue or moves it to another column."
    main := false
    starts := .actor "planner"
    ends := [.field "issue" "title", .field "issue" "state"]
    steps := ["change_column"]
    decisions := ["edit_issue_title", "edit_issue_description", "edit_issue_priority"] }]

end Workspace

end Curvier
