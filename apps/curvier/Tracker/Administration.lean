import Tracker.Templates

/-!
# Team administration

Creating a team with its workflow, label groups, editing workflow states, the assignee and
cycle copies that filters read, blocked-issue counts and structured shared views.
-/

open Memex Memex.KernelApp Memex.KernelAppStd Memex.DerivedTypes

namespace Curvier

/-! Expressions and checks that several commands share. -/

def workflowArchiveInProgress : Check :=
  check "workflow_archive_in_progress"
    "Resume this team's workflow archive before changing its configuration."
    (neg (isSet (f "t.archive_pending")))

def invalidLabelGroup : Check :=
  check "invalid_label_group" "Choose a single-select label group."
    (eq (f "g.is_group") (.lit (.bool true)))

def archivedLabelGroup : Check :=
  check "archived_label_group" "Choose an active label group." (neg (isSet (f "g.archived_at")))

def labelScopeExplicit : Expr := either (isSet (f "g.team")) (isSet (f "t.id"))

def labelGroupScopeMatches : Expr := either (eq (f "g.team") (f "t.id")) (neg labelScopeExplicit)

def labelGroupMoveInProgressG : Check :=
  check "label_group_move_in_progress_g"
    "Resume the label's group move before changing its catalog entry or issue selections."
    (neg (isSet (f "g.group_move")))

def foreignIssueGroupWorkspace : Check :=
  check "foreign_issue_group_workspace" "Choose a label group in the issue's workspace."
    (eq (f "g.root") (f "i.root"))

def issueAcceptsLabelGroup : Expr :=
  either (neg (isSet (f "g.team"))) (eq (f "g.team") (f "i.team"))

def foreignIssueGroupTeam : Check :=
  check "foreign_issue_group_team" "Choose a workspace group or a group from the issue's team."
    issueAcceptsLabelGroup

def wrongGroupedLabel : Check :=
  check "wrong_grouped_label" "Choose a label from this group." (eq (f "l.group") (f "g.id"))

def foreignGroupedLabelWorkspace : Check :=
  check "foreign_grouped_label_workspace" "Choose a label in the issue's workspace."
    (eq (f "l.root") (f "i.root"))

def labelMemberScopeExplicit : Expr := either (isSet (f "l.team")) (isSet (f "g.team"))

def labelGroupMemberScopeMatches : Expr :=
  either (eq (f "l.team") (f "g.team")) (neg labelMemberScopeExplicit)

def foreignGroupedLabelTeam : Check :=
  check "foreign_grouped_label_team" "Choose a label in the group's scope."
    labelGroupMemberScopeMatches

def groupSlotOccupied : Check :=
  check "group_slot_occupied" "This group already has a selected label. Refresh the issue labels."
    (neg (isSet (f "slot.selected")))

def groupSelectionChanged : Check :=
  check "group_selection_changed" "The selected label changed. Refresh the issue labels."
    (eq (f "slot.selected") (f "input.previous"))

def groupSelectionAlreadyApplied : Check :=
  check "group_selection_already_applied" "That label is already on this issue."
    (neg (eq (f "l.id") (f "previous.id")))

def labelGroupMoveInProgressPrevious : Check :=
  check "label_group_move_in_progress_previous"
    "Resume the label's group move before changing its catalog entry or issue selections."
    (neg (isSet (f "previous.group_move")))

def workflowWrongWorkspace : Check :=
  check "workflow_wrong_workspace" "Choose a team from this workspace." (eq (f "t.root") (f "r.id"))

def workflowTeamDeleted : Check :=
  check "workflow_team_deleted" "Choose a team that has not been deleted." (neg (f "t.deleted"))

def workflowRevisionConflict : Check :=
  check "workflow_revision_conflict" "Workflow changed; reload before editing."
    (eq (f "t.workflow_revision") (f "input.expected_revision"))

def workflowRevisionExhausted : Check :=
  check "workflow_revision_exhausted" "This workflow has no remaining revisions."
    (lt (f "t.workflow_revision") (int 9007199254740991))

def workflowEmptyName : Check :=
  check "workflow_empty_name" "Enter a state name." (fieldIsNot "input.name" "")

def workflowBacklogStatus : Expr :=
  either (fieldIsNot "input.category" "backlog") (fieldIs "input.status" "backlog")

def workflowUnstartedStatus : Expr :=
  either (fieldIsNot "input.category" "unstarted") (fieldIs "input.status" "todo")

def workflowStartedStatus : Expr :=
  either (fieldIsNot "input.category" "started") (fieldIs "input.status" "in_progress")

def workflowCompletedStatus : Expr :=
  either (fieldIsNot "input.category" "completed") (fieldIs "input.status" "done")

def workflowCanceledStatus : Expr :=
  either (fieldIsNot "input.category" "canceled") (fieldIs "input.status" "canceled")

def workflowStateWrongTeam : Check :=
  check "workflow_state_wrong_team" "Choose a state in this team's workflow."
    (eq (f "s.team") (f "t.id"))

def workflowEditCategoryAllowed : Expr :=
  either (neg (isSet (f "input.category"))) (eq (f "input.category") (f "s.category"))

def workflowCanBecomeDefault : Expr :=
  either (fieldIs "s.category" "backlog") (fieldIs "s.category" "unstarted")

def notATrashIssue : Check :=
  check "not_a_trash_issue" "Choose an issue." (fieldIs "i.kind" "issue")

def sharedViewEmptyExpression : Check :=
  check "shared_view_empty_expression" "Supply a nonempty validated issue filter expression."
    (fieldIsNot "input.expression" "")

namespace Administration

/-! ## Record types -/

def trackerTeamCreation : RecordType where
  id := "tracker_team_creation"
  fields := [ref "team" "tracker_team", fld "created_at" .timestamp true]
  uniques := [["team"]]

def trackerIssueLabelGroupSlot : RecordType where
  id := "tracker_issue_label_group_slot"
  fields := [ref "item" "tracker_item", ref "group" "tracker_label", fld "item_id" .uuid true,
    fld "group_id" .uuid true, ref "selected" "tracker_label" false]
  uniques := [["item_id", "group_id"]]
  queryable := ["item_id", "group_id"]

def types : List RecordType := [trackerTeamCreation, trackerIssueLabelGroupSlot]

/-! ## Counts -/

def rollups : List RelationRollup := [
  { id := "tracker_team_workflow_state_count"
    targetType := "tracker_team"
    generation := 1
    outputField := "workflow_state_count"
    sourceType := "tracker_state"
    sourceGeneration := 1
    relationField := "team"
    operation := .count
    cap := some { limit := 100
                  code := "workflow_catalog_full"
                  reason := "This team's workflow catalog already has 100 states." } },
  { id := "tracker_item_open_blocker_count"
    targetType := "tracker_item"
    generation := 1
    outputField := "open_blocker_count"
    sourceType := "tracker_issue_relation"
    sourceGeneration := 1
    relationField := "target"
    operation := .count
    filter := some (both (fieldIs "kind" "blocks")
        (both (f "active") (either (fieldIsNot "source.status" "done") (f "source.deleted"))))
    hop := some { field := "source"
                  type := "tracker_item"
                  reads := ["status", "deleted"]
                  budget := 128
                  code := "blocker_fanout_exceeded"
                  reason := "Reduce this issue's outgoing links to 128 or fewer before changing its status or deleting it." } }]

/-! ## Follow-on writes -/

def followOns : List FollowOn := [
  { id := "tracker_project_issue_assignee_id"
    typeID := "tracker_issue_assignment"
    generation := 1
    condition := fieldIsNot "__derive_event" "delete"
    actions := [
        { id := "project_issue_assignee_id"
          kind := .update
          typeID := "tracker_item"
          generation := 1
          fields := [{ fieldID := "assignee_id", expression := f "assignee_id" }]
          targetField := some "item" }] },
  { id := "tracker_project_issue_cycle_id"
    typeID := "tracker_cycle_assignment"
    generation := 1
    condition := fieldIsNot "__derive_event" "delete"
    actions := [
        { id := "project_issue_cycle_id"
          kind := .update
          typeID := "tracker_item"
          generation := 1
          fields := [{ fieldID := "cycle_id", expression := f "cycle_id" }]
          targetField := some "item" }] }]

/-! ## Commands -/

def trackerCreateTeamWithStates : Command where
  name := "tracker_create_team_with_states"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", param "key" .str, param "name" .str]
  bindings := [bindInput "r" "tracker_root" "root"]
  checks := [emptyTeamKey, emptyTeamName,
    check "team_position_exhausted" "The tracker has no remaining team positions."
      (lt (f "r.next_position") (int 9223372036854775807))]
  effects := [.update "r" [("next_position", plus "r.next_position" (int 1))],
    .create "t" "tracker_team" [("root", f "r.id"), ("key", f "input.key"),
      ("name", f "input.name"), ("next_number", int 1), ("position", f "r.next_position"),
      ("workflow_revision", int 1), ("deleted", .lit (.bool true))],
    .create "key_alias" "tracker_team_alias" [("team", f "t.id"), ("key", f "input.key")],
    .create "creation" "tracker_team_creation" [("team", f "t.id"), ("created_at", f "now")],
    .create "backlog" "tracker_state" [("team", f "t.id"), ("key", str "backlog"),
      ("name", str "Backlog"), ("category", str "backlog"), ("status", str "backlog"),
      ("color", str "#94a3b8"), ("position", int 10), ("description", str ""),
      ("active", .lit (.bool true)), ("system", .lit (.bool false))],
    .create "todo" "tracker_state" [("team", f "t.id"), ("key", str "todo"), ("name", str "Todo"),
      ("category", str "unstarted"), ("status", str "todo"), ("color", str "#64748b"),
      ("position", int 20), ("description", str ""), ("active", .lit (.bool true)),
      ("system", .lit (.bool false))],
    .create "in_progress" "tracker_state" [("team", f "t.id"), ("key", str "in_progress"),
      ("name", str "In progress"), ("category", str "started"), ("status", str "in_progress"),
      ("color", str "#eab308"), ("position", int 30), ("description", str ""),
      ("active", .lit (.bool true)), ("system", .lit (.bool false))],
    .create "in_review" "tracker_state" [("team", f "t.id"), ("key", str "in_review"),
      ("name", str "In review"), ("category", str "started"), ("status", str "in_review"),
      ("color", str "#eab308"), ("position", int 40), ("description", str ""),
      ("active", .lit (.bool true)), ("system", .lit (.bool false))],
    .create "done" "tracker_state" [("team", f "t.id"), ("key", str "done"), ("name", str "Done"),
      ("category", str "completed"), ("status", str "done"), ("color", str "#22c55e"),
      ("position", int 50), ("description", str ""), ("active", .lit (.bool true)),
      ("system", .lit (.bool false))],
    .create "canceled" "tracker_state" [("team", f "t.id"), ("key", str "canceled"),
      ("name", str "Canceled"), ("category", str "canceled"), ("status", str "canceled"),
      ("color", str "#ef4444"), ("position", int 60), ("description", str ""),
      ("active", .lit (.bool true)), ("system", .lit (.bool false))],
    .create "duplicate" "tracker_state" [("team", f "t.id"), ("key", str "duplicate"),
      ("name", str "Duplicate"), ("category", str "canceled"), ("status", str "duplicate"),
      ("color", str "#ef4444"), ("position", int 70), ("description", str ""),
      ("active", .lit (.bool true)), ("system", .lit (.bool true))]]

def trackerPublishTeamWithDefault : Command where
  name := "tracker_publish_team_with_default"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "team" "tracker_team",
    refParam "default_state" "tracker_state", refParam "creation" "tracker_team_creation"]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "t" "tracker_team" "team",
    bindInput "s" "tracker_state" "default_state", bindInput "c" "tracker_team_creation" "creation"]
  checks := [
    check "wrong_new_team_workspace" "Choose a team in this workspace." (eq (f "t.root") (f "r.id")),
    check "wrong_new_team_creation" "Choose the creation metadata for this team."
      (eq (f "c.team") (f "t.id")),
    check "already_published_team" "Choose a team waiting for its first workflow."
      (neg (isSet (f "t.default_state"))),
    check "wrong_new_team_default" "Choose a state from this team's workflow."
      (eq (f "s.team") (f "t.id")),
    check "initial_team_default" "Choose the initial Backlog state." (fieldIs "s.key" "backlog"),
    unavailableState, workflowArchiveInProgress]
  effects := [.update "t" [("default_state", f "s.id"), ("deleted", .lit (.bool false))]]

def trackerCreateLabelGroup : Command where
  name := "tracker_create_label_group"
  roles := ["owner", "admin", "member"]
  params := [refParam "root" "tracker_root", refParam "team" "tracker_team" false,
    param "name" .str, param "color" .str, param "description" .markdown]
  bindings := [bindInput "r" "tracker_root" "root",
    bindInput "t" "tracker_team" "team" (optional := true)]
  checks := [emptyLabelName, emptyLabelColor, labelTeamScope, deletedLabelTeam]
  effects := [
    .create "l" "tracker_label" [("root", f "r.id"), ("team", f "t.id"),
      ("is_group", .lit (.bool true)), ("position", f "now"), ("legacy_revision", int 1),
      ("created_at", f "now"), ("updated_at", f "now"), ("name", f "input.name"),
      ("color", f "input.color"), ("description", f "input.description")]]

def trackerCreateGroupedLabel : Command where
  name := "tracker_create_grouped_label"
  roles := ["owner", "admin", "member"]
  params := [refParam "root" "tracker_root", refParam "team" "tracker_team" false,
    param "name" .str, param "color" .str, param "description" .markdown,
    refParam "group" "tracker_label"]
  bindings := [bindInput "r" "tracker_root" "root",
    bindInput "t" "tracker_team" "team" (optional := true), bindInput "g" "tracker_label" "group"]
  checks := [emptyLabelName, emptyLabelColor, labelTeamScope, deletedLabelTeam, invalidLabelGroup,
    archivedLabelGroup,
    check "foreign_group_workspace" "Choose a label group in this workspace."
      (eq (f "g.root") (f "r.id")),
    check "foreign_group_scope" "A label shares its group's workspace or team."
      labelGroupScopeMatches,
    labelGroupMoveInProgressG]
  effects := [
    .create "l" "tracker_label" [("root", f "r.id"), ("team", f "t.id"), ("group", f "g.id"),
      ("position", f "now"), ("legacy_revision", int 1), ("created_at", f "now"),
      ("updated_at", f "now"), ("name", f "input.name"), ("color", f "input.color"),
      ("description", f "input.description")]]

def trackerFirstGroupedLabel : Command where
  name := "tracker_first_grouped_label"
  roles := ["owner", "admin", "member"]
  params := [refParam "item" "tracker_item", refParam "label" "tracker_label"]
  bindings := [bindInput "i" "tracker_item" "item", bindInput "l" "tracker_label" "label",
    bindField "g" "tracker_label" "l" "group"]
  checks := [notAnActiveIssue, foreignIssueGroupWorkspace, foreignIssueGroupTeam, invalidLabelGroup,
    archivedLabelGroup, archivedLabel, wrongGroupedLabel, foreignGroupedLabelWorkspace,
    foreignGroupedLabelTeam, labelGroupMoveInProgressL, labelGroupMoveInProgressG]
  effects := [
    .create "slot" "tracker_issue_label_group_slot" [("item", f "i.id"), ("group", f "g.id"),
      ("item_id", f "i.id"), ("group_id", f "g.id"), ("selected", f "l.id")],
    .addLink "i" "labels" (f "l.id"), .addLink "l" "issues" (f "i.id")]

def trackerSelectGroupedLabel : Command where
  name := "tracker_select_grouped_label"
  roles := ["owner", "admin", "member"]
  params := [refParam "slot" "tracker_issue_label_group_slot", refParam "label" "tracker_label"]
  bindings := [bindInput "slot" "tracker_issue_label_group_slot" "slot",
    bindField "i" "tracker_item" "slot" "item", bindField "g" "tracker_label" "slot" "group",
    bindInput "l" "tracker_label" "label"]
  checks := [notAnActiveIssue, foreignIssueGroupWorkspace, foreignIssueGroupTeam, invalidLabelGroup,
    archivedLabelGroup, archivedLabel, wrongGroupedLabel, foreignGroupedLabelWorkspace,
    foreignGroupedLabelTeam, groupSlotOccupied, labelGroupMoveInProgressL,
    labelGroupMoveInProgressG]
  effects := [.update "slot" [("selected", f "l.id")], .addLink "i" "labels" (f "l.id"),
    .addLink "l" "issues" (f "i.id")]

def trackerReplaceGroupedLabel : Command where
  name := "tracker_replace_grouped_label"
  roles := ["owner", "admin", "member"]
  params := [refParam "slot" "tracker_issue_label_group_slot", refParam "previous" "tracker_label",
    refParam "label" "tracker_label"]
  bindings := [bindInput "slot" "tracker_issue_label_group_slot" "slot",
    bindField "i" "tracker_item" "slot" "item", bindField "g" "tracker_label" "slot" "group",
    bindInput "previous" "tracker_label" "previous", bindInput "l" "tracker_label" "label"]
  checks := [notAnActiveIssue, foreignIssueGroupWorkspace, foreignIssueGroupTeam, invalidLabelGroup,
    archivedLabelGroup, archivedLabel, wrongGroupedLabel, foreignGroupedLabelWorkspace,
    foreignGroupedLabelTeam, groupSelectionChanged, groupSelectionAlreadyApplied,
    labelGroupMoveInProgressL, labelGroupMoveInProgressG, labelGroupMoveInProgressPrevious]
  effects := [.update "slot" [("selected", f "l.id")], .removeLink "i" "labels" (f "previous.id"),
    .removeLink "previous" "issues" (f "i.id"), .addLink "i" "labels" (f "l.id"),
    .addLink "l" "issues" (f "i.id")]

def trackerClearGroupedLabel : Command where
  name := "tracker_clear_grouped_label"
  roles := ["owner", "admin", "member"]
  params := [refParam "slot" "tracker_issue_label_group_slot", refParam "previous" "tracker_label"]
  bindings := [bindInput "slot" "tracker_issue_label_group_slot" "slot",
    bindField "i" "tracker_item" "slot" "item", bindField "g" "tracker_label" "slot" "group",
    bindInput "previous" "tracker_label" "previous"]
  checks := [notAnActiveIssue, foreignIssueGroupWorkspace, foreignIssueGroupTeam,
    groupSelectionChanged, labelGroupMoveInProgressG, labelGroupMoveInProgressPrevious]
  effects := [.update "slot" [("selected", .lit .none)], .removeLink "i" "labels" (f "previous.id"),
    .removeLink "previous" "issues" (f "i.id")]

def trackerCreateWorkflowState : Command where
  name := "tracker_create_workflow_state"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "team" "tracker_team",
    param "expected_revision" .int, param "key" .str, param "name" .str, param "category" .str,
    param "status" .str, param "color" .str, param "description" .markdown]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "t" "tracker_team" "team"]
  checks := [workflowWrongWorkspace, workflowTeamDeleted, workflowRevisionConflict,
    workflowRevisionExhausted,
    check "workflow_position_exhausted" "This workflow has no remaining state positions."
      (lt (f "input.expected_revision") (int 9007197107257344)),
    check "workflow_empty_key" "Enter a state key." (fieldIsNot "input.key" ""), workflowEmptyName,
    check "workflow_invalid_category" "Choose an ordinary workflow category."
      (fieldIsNot "input.category" "triage"),
    check "workflow_reserved_backlog" "Choose a key that does not belong to a built-in state."
      (fieldIsNot "input.key" "backlog"),
    check "workflow_reserved_todo" "Choose a key that does not belong to a built-in state."
      (fieldIsNot "input.key" "todo"),
    check "workflow_reserved_in_progress" "Choose a key that does not belong to a built-in state."
      (fieldIsNot "input.key" "in_progress"),
    check "workflow_reserved_in_review" "Choose a key that does not belong to a built-in state."
      (fieldIsNot "input.key" "in_review"),
    check "workflow_reserved_done" "Choose a key that does not belong to a built-in state."
      (fieldIsNot "input.key" "done"),
    check "workflow_reserved_canceled" "Choose a key that does not belong to a built-in state."
      (fieldIsNot "input.key" "canceled"),
    check "workflow_reserved_duplicate" "Choose a key that does not belong to a built-in state."
      (fieldIsNot "input.key" "duplicate"),
    check "workflow_backlog_status" "A backlog state uses compatibility status backlog."
      workflowBacklogStatus,
    check "workflow_unstarted_status" "A unstarted state uses compatibility status todo."
      workflowUnstartedStatus,
    check "workflow_started_status" "A started state uses compatibility status in_progress."
      workflowStartedStatus,
    check "workflow_completed_status" "A completed state uses compatibility status done."
      workflowCompletedStatus,
    check "workflow_canceled_status" "A canceled state uses compatibility status canceled."
      workflowCanceledStatus,
    workflowArchiveInProgress]
  effects := [
    .create "s" "tracker_state" [("team", f "t.id"),
      ("position", .add (int 2147483648) (f "input.expected_revision")),
      ("active", .lit (.bool true)), ("system", .lit (.bool false)), ("key", f "input.key"),
      ("name", f "input.name"), ("category", f "input.category"), ("status", f "input.status"),
      ("color", f "input.color"), ("description", f "input.description")],
    .update "t" [("workflow_revision", plus "t.workflow_revision" (int 1))]]

def trackerEditWorkflowState : Command where
  name := "tracker_edit_workflow_state"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "team" "tracker_team",
    param "expected_revision" .int, refParam "state" "tracker_state", param "name" .str false,
    param "color" .str false, param "description" .markdown false, param "category" .str false]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "t" "tracker_team" "team",
    bindInput "s" "tracker_state" "state"]
  checks := [workflowWrongWorkspace, workflowTeamDeleted, workflowRevisionConflict,
    workflowRevisionExhausted, workflowStateWrongTeam, unavailableState,
    check "workflow_category_immutable" "State categories cannot change."
      workflowEditCategoryAllowed,
    workflowEmptyName, workflowArchiveInProgress]
  effects := [
    .update "s" [("name", .ite (isSet (f "input.name")) (f "input.name") (f "s.name")),
      ("color", .ite (isSet (f "input.color")) (f "input.color") (f "s.color")),
      ("description", .ite (isSet (f "input.description")) (f "input.description")
          (f "s.description"))],
    .update "t" [("workflow_revision", plus "t.workflow_revision" (int 1))]]

def trackerSetWorkflowDefault : Command where
  name := "tracker_set_workflow_default"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "team" "tracker_team",
    param "expected_revision" .int, refParam "state" "tracker_state"]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "t" "tracker_team" "team",
    bindInput "s" "tracker_state" "state"]
  checks := [workflowWrongWorkspace, workflowTeamDeleted, workflowRevisionConflict,
    workflowRevisionExhausted, workflowStateWrongTeam, unavailableState,
    check "workflow_bad_default" "Defaults must be Backlog or Unstarted states."
      workflowCanBecomeDefault,
    workflowArchiveInProgress]
  effects := [
    .update "t" [("default_state", f "s.id"),
      ("workflow_revision", plus "t.workflow_revision" (int 1))]]

def trackerSyncIssueAssignee : Command where
  name := "tracker_sync_issue_assignee"
  roles := ["owner"]
  params := [refParam "assignment" "tracker_issue_assignment"]
  bindings := [bindInput "a" "tracker_issue_assignment" "assignment",
    bindField "i" "tracker_item" "a" "item"]
  checks := [notATrashIssue]
  effects := [.update "i" [("assignee_id", f "a.assignee_id")]]

def trackerSyncIssueCycle : Command where
  name := "tracker_sync_issue_cycle"
  roles := ["owner"]
  params := [refParam "assignment" "tracker_cycle_assignment"]
  bindings := [bindInput "a" "tracker_cycle_assignment" "assignment",
    bindField "i" "tracker_item" "a" "item"]
  checks := [notATrashIssue]
  effects := [.update "i" [("cycle_id", f "a.cycle_id")]]

def trackerCreateStructuredSharedView : Command where
  name := "tracker_create_structured_shared_view"
  roles := ["owner", "admin", "member"]
  params := [refParam "root" "tracker_root", param "request_hash" .str, param "name" .str,
    param "description" .text, param "display_order" .int, refParam "team" "tracker_team" false,
    param "team_context" .bool, param "expression" .text]
  bindings := [bindInput "r" "tracker_root" "root",
    bindInput "t" "tracker_team" "team" (optional := true)]
  checks := [sharedViewEmptyName, sharedViewContextMissing, sharedViewTeamWorkspace,
    sharedViewTeamDeleted, sharedViewOrderRange, sharedViewOrderLowerBound,
    sharedViewEmptyExpression]
  effects := [
    .create "v" "tracker_shared_view" [("root", f "r.id"), ("owner_id", f "actor"),
      ("revision", int 1), ("deleted", .lit (.bool false)), ("created_at", f "now"),
      ("updated_at", f "now"), ("name", f "input.name"), ("description", f "input.description"),
      ("display_order", f "input.display_order"), ("team", f "input.team"),
      ("team_context", f "input.team_context"), ("expression", f "input.expression")]]

def trackerUpdateStructuredSharedView : Command where
  name := "tracker_update_structured_shared_view"
  roles := ["owner", "admin", "member"]
  params := [refParam "root" "tracker_root", refParam "view" "tracker_shared_view",
    param "expected_revision" .int, param "request_hash" .str, param "name" .str,
    param "description" .text, param "display_order" .int, refParam "team" "tracker_team" false,
    param "team_context" .bool, param "expression" .text]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "v" "tracker_shared_view" "view",
    bindInput "t" "tracker_team" "team" (optional := true)]
  checks := [sharedViewWrongWorkspace, sharedViewWrongOwner, sharedViewDeleted,
    sharedViewRevisionConflict, sharedViewRevisionExhausted, sharedViewEmptyName,
    sharedViewContextMissing, sharedViewTeamWorkspace, sharedViewTeamDeleted, sharedViewOrderRange,
    sharedViewOrderLowerBound, sharedViewEmptyExpression, issueViewContextualUpdateRequired,
    viewResultKindChanged]
  effects := [
    .update "v" [("updated_at", f "now"), ("revision", plus "v.revision" (int 1)),
      ("name", f "input.name"), ("description", f "input.description"),
      ("display_order", f "input.display_order"), ("team", f "input.team"),
      ("team_context", f "input.team_context"), ("status", .lit .none), ("priority", .lit .none),
      ("has_due_date", .lit .none), ("subissue", .lit .none), ("expression", f "input.expression")]]

def commands : List Command := [
  trackerCreateTeamWithStates, trackerPublishTeamWithDefault, trackerCreateLabelGroup,
  trackerCreateGroupedLabel, trackerFirstGroupedLabel, trackerSelectGroupedLabel,
  trackerReplaceGroupedLabel, trackerClearGroupedLabel, trackerCreateWorkflowState,
  trackerEditWorkflowState, trackerSetWorkflowDefault, trackerSyncIssueAssignee,
  trackerSyncIssueCycle, trackerCreateStructuredSharedView, trackerUpdateStructuredSharedView]

/-! ## Views -/

def trackerTeamCreationsView : View where
  name := "tracker_team_creations"
  root := "tracker_team"
  member := "tracker_team_creation"
  relation := "team"
  reason := str "team creation metadata"

def views : List View := [trackerTeamCreationsView]

/-! ## Conditions -/

def conditions : List Condition := [
  { id := "label_scope_explicit"
    meaning := "The new label or group has a team scope."
    holds := .expr labelScopeExplicit
    examples := [{ env := [], holds := false }, { env := [("g.team", .str "team")], holds := true }]
    question := "Does the label or group name a team?" },
  { id := "label_member_scope_explicit"
    meaning := "The selected label or group has a team scope."
    holds := .expr labelMemberScopeExplicit
    examples := [{ env := [], holds := false }, { env := [("l.team", .str "team")], holds := true }]
    question := "Does the selected label or group name a team?" },
  { id := "label_group_scope_matches"
    meaning := "A label and its group use the same scope."
    holds := .expr labelGroupScopeMatches
    examples := [{ env := [], holds := true },
        { env := [("g.team", .str "team"), ("t.id", .str "other")], holds := false }]
    question := "Is the label being created in the group's scope?" },
  { id := "label_group_member_scope_matches"
    meaning := "A grouped label shares its group's scope."
    holds := .expr labelGroupMemberScopeMatches
    examples := [{ env := [], holds := true },
        { env := [("l.team", .str "team"), ("g.team", .str "team")], holds := true },
        { env := [("g.team", .str "team")], holds := false }]
    question := "Is the selected label in the same workspace or team scope as its group?" },
  { id := "group_managed_label"
    meaning := "A group and its members use the single-select commands."
    holds := .expr groupManagedLabel
    examples := [{ env := [], holds := false },
        { env := [("l.is_group", .bool true)], holds := true },
        { env := [("l.group", .str "group")], holds := true }]
    question := "Does this label belong to the group workflow?" },
  { id := "ungrouped_label"
    meaning := "The original assignment commands apply to ungrouped labels."
    holds := .expr ungroupedLabel
    examples := [{ env := [], holds := true },
        { env := [("l.group", .str "group")], holds := false }]
    question := "Can the original issue label command run for this label?" },
  { id := "workspace_label_group"
    meaning := "A workspace label group has no team."
    holds := .expr (neg (isSet (f "g.team")))
    examples := [{ env := [], holds := true }, { env := [("g.team", .str "team")], holds := false }]
    question := "Is this a workspace label group?" },
  { id := "issue_accepts_label_group"
    meaning := "A workspace group applies to any issue in scope. A team group applies within its team."
    holds := .expr issueAcceptsLabelGroup
    examples := [{ env := [], holds := true },
        { env := [("g.team", .str "team"), ("i.team", .str "other")], holds := false }]
    question := "Can this issue use the group's team scope?" },
  { id := "workflow_backlog_status"
    meaning := "A backlog state keeps compatibility status backlog."
    holds := .expr workflowBacklogStatus
    examples := [
        { env := [("input.category", .str "backlog"), ("input.status", .str "backlog")]
          holds := true },
        { env := [("input.category", .str "backlog"), ("input.status", .str "invalid")]
          holds := false }]
    question := "Does the backlog state use its compatibility status?" },
  { id := "workflow_unstarted_status"
    meaning := "A unstarted state keeps compatibility status todo."
    holds := .expr workflowUnstartedStatus
    examples := [
        { env := [("input.category", .str "unstarted"), ("input.status", .str "todo")]
          holds := true },
        { env := [("input.category", .str "unstarted"), ("input.status", .str "invalid")]
          holds := false }]
    question := "Does the unstarted state use its compatibility status?" },
  { id := "workflow_started_status"
    meaning := "A started state keeps compatibility status in_progress."
    holds := .expr workflowStartedStatus
    examples := [
        { env := [("input.category", .str "started"), ("input.status", .str "in_progress")]
          holds := true },
        { env := [("input.category", .str "started"), ("input.status", .str "invalid")]
          holds := false }]
    question := "Does the started state use its compatibility status?" },
  { id := "workflow_completed_status"
    meaning := "A completed state keeps compatibility status done."
    holds := .expr workflowCompletedStatus
    examples := [
        { env := [("input.category", .str "completed"), ("input.status", .str "done")]
          holds := true },
        { env := [("input.category", .str "completed"), ("input.status", .str "invalid")]
          holds := false }]
    question := "Does the completed state use its compatibility status?" },
  { id := "workflow_canceled_status"
    meaning := "A canceled state keeps compatibility status canceled."
    holds := .expr workflowCanceledStatus
    examples := [
        { env := [("input.category", .str "canceled"), ("input.status", .str "canceled")]
          holds := true },
        { env := [("input.category", .str "canceled"), ("input.status", .str "invalid")]
          holds := false }]
    question := "Does the canceled state use its compatibility status?" },
  { id := "workflow_edit_category_allowed"
    meaning := "A state keeps its category."
    holds := .expr workflowEditCategoryAllowed
    examples := [{ env := [], holds := true },
        { env := [("input.category", .str "started"), ("s.category", .str "started")]
          holds := true },
        { env := [("input.category", .str "started"), ("s.category", .str "completed")]
          holds := false }]
    question := "Does the edit keep the existing category?" },
  { id := "workflow_can_become_default"
    meaning := "A team defaults to a Backlog or Unstarted state."
    holds := .expr workflowCanBecomeDefault
    examples := [{ env := [("s.category", .str "backlog")], holds := true },
        { env := [("s.category", .str "unstarted")], holds := true },
        { env := [("s.category", .str "completed")], holds := false }]
    question := "Can this state be the team's default?" }]

/-! ## Decisions -/

def decisions : List AppDecision := [
  { id := "tracker_edit_workflow_state_name"
    question := "Which name should this state store?"
    purpose := "Keep the current state name when the caller leaves it out."
    command := "tracker_edit_workflow_state"
    decides := .value "s" "name"
    outcomes := [
        { name := "Use the supplied name"
          when := .cond "name_supplied"
          value := some (f "input.name") }]
    otherwise := { name := "Keep the current name", value := some (f "s.name") } },
  { id := "tracker_edit_workflow_state_color"
    question := "Which color should this state store?"
    purpose := "Keep the current state color when the caller leaves it out."
    command := "tracker_edit_workflow_state"
    decides := .value "s" "color"
    outcomes := [
        { name := "Use the supplied color"
          when := .cond "color_supplied"
          value := some (f "input.color") }]
    otherwise := { name := "Keep the current color", value := some (f "s.color") } },
  { id := "tracker_edit_workflow_state_description"
    question := "Which description should this state store?"
    purpose := "Keep the current state description when the caller leaves it out."
    command := "tracker_edit_workflow_state"
    decides := .value "s" "description"
    outcomes := [
        { name := "Use the supplied description"
          when := .cond "description_supplied"
          value := some (f "input.description") }]
    otherwise := { name := "Keep the current description", value := some (f "s.description") } }]

/-! ## Labels and purposes -/

def notes : List Note := [
  label (.field "tracker_team_creation" "team") "Newly created team",
  label (.field "tracker_team_creation" "created_at") "Team creation time",
  purpose (.view "tracker_team_creations") "Read the recorded creation time of a new team.",
  { subject := .command "tracker_create_team_with_states"
    purpose := "Allocate the team position and key with the standard workflow states." },
  { subject := .command "tracker_publish_team_with_default"
    purpose := "Publish the newly created team with its own initial Backlog state." },
  label (.input "tracker_create_team_with_states" "root") "Tracker workspace",
  label (.input "tracker_create_team_with_states" "key") "key",
  label (.input "tracker_create_team_with_states" "name") "Saved filter name",
  label (.input "tracker_publish_team_with_default" "root") "Tracker workspace",
  label (.input "tracker_publish_team_with_default" "team") "Optional team for the issue query",
  label (.input "tracker_publish_team_with_default" "default_state") "default_state",
  label (.input "tracker_publish_team_with_default" "creation") "creation",
  label (.field "tracker_label" "is_group") "Single-select group",
  label (.field "tracker_label" "group") "Containing label group",
  label (.field "tracker_issue_label_group_slot" "item") "Labelled issue",
  label (.field "tracker_issue_label_group_slot" "group") "Single-select group",
  label (.field "tracker_issue_label_group_slot" "item_id") "Labelled issue identifier",
  label (.field "tracker_issue_label_group_slot" "group_id") "Single-select group identifier",
  label (.field "tracker_issue_label_group_slot" "selected") "Selected label",
  { subject := .command "tracker_create_label_group"
    purpose := "Create a single-select group in the workspace or a team." },
  label (.input "tracker_create_label_group" "root") "Tracker workspace",
  label (.input "tracker_create_label_group" "team") "Label's team",
  label (.input "tracker_create_label_group" "name") "Label name",
  label (.input "tracker_create_label_group" "color") "Label color",
  label (.input "tracker_create_label_group" "description") "Label description",
  purpose (.command "tracker_create_grouped_label") "Add a label to a group in its own scope.",
  label (.input "tracker_create_grouped_label" "root") "Tracker workspace",
  label (.input "tracker_create_grouped_label" "team") "Label's team",
  label (.input "tracker_create_grouped_label" "name") "Label name",
  label (.input "tracker_create_grouped_label" "color") "Label color",
  label (.input "tracker_create_grouped_label" "description") "Label description",
  label (.input "tracker_create_grouped_label" "group") "Label group",
  { subject := .command "tracker_first_grouped_label"
    purpose := "Apply the first selection in this group on the issue." },
  label (.input "tracker_first_grouped_label" "item") "Issue",
  label (.input "tracker_first_grouped_label" "label") "Selected label",
  purpose (.command "tracker_select_grouped_label") "Apply a label to a cleared group on the issue.",
  label (.input "tracker_select_grouped_label" "slot") "Issue's selection in the group",
  label (.input "tracker_select_grouped_label" "label") "Selected label",
  { subject := .command "tracker_replace_grouped_label"
    purpose := "Replace the current selection in this group on the issue." },
  label (.input "tracker_replace_grouped_label" "slot") "Issue's selection in the group",
  label (.input "tracker_replace_grouped_label" "previous") "Previous label",
  label (.input "tracker_replace_grouped_label" "label") "Selected label",
  { subject := .command "tracker_clear_grouped_label"
    purpose := "Remove the selected label from this group on the issue." },
  label (.input "tracker_clear_grouped_label" "slot") "Issue's selection in the group",
  label (.input "tracker_clear_grouped_label" "previous") "Previous label",
  label (.field "tracker_team" "workflow_state_count") "Stored workflow states" "states",
  { subject := .total "tracker_team" "workflow_state_count"
    purpose := "Keep workflow catalogs within a complete readable page." },
  { subject := .command "tracker_create_workflow_state"
    purpose := "Create an ordinary logical state using its category's compatibility status." },
  { subject := .command "tracker_edit_workflow_state"
    purpose := "Edit a state's name, color or description without changing its identity." },
  { subject := .command "tracker_set_workflow_default"
    purpose := "Choose a Backlog or Unstarted default for new issues." },
  label (.input "tracker_create_workflow_state" "root") "Tracker workspace",
  label (.input "tracker_create_workflow_state" "team") "Optional team for the issue query",
  { subject := .input "tracker_create_workflow_state" "expected_revision"
    label := "Last seen revision"
    unit := some "revisions" },
  label (.input "tracker_create_workflow_state" "key") "key",
  label (.input "tracker_create_workflow_state" "name") "Saved filter name",
  label (.input "tracker_create_workflow_state" "category") "category",
  label (.input "tracker_create_workflow_state" "status") "status",
  label (.input "tracker_create_workflow_state" "color") "color",
  label (.input "tracker_create_workflow_state" "description") "description",
  label (.input "tracker_edit_workflow_state" "root") "Tracker workspace",
  label (.input "tracker_edit_workflow_state" "team") "Optional team for the issue query",
  label (.input "tracker_edit_workflow_state" "expected_revision") "Last seen revision" "revisions",
  label (.input "tracker_edit_workflow_state" "state") "state",
  label (.input "tracker_edit_workflow_state" "name") "Saved filter name",
  label (.input "tracker_edit_workflow_state" "color") "color",
  label (.input "tracker_edit_workflow_state" "description") "description",
  label (.input "tracker_edit_workflow_state" "category") "category",
  label (.input "tracker_set_workflow_default" "root") "Tracker workspace",
  label (.input "tracker_set_workflow_default" "team") "Optional team for the issue query",
  label (.input "tracker_set_workflow_default" "expected_revision") "Last seen revision" "revisions",
  label (.input "tracker_set_workflow_default" "state") "state",
  label (.field "tracker_item" "assignee_id") "Assigned user identifier",
  label (.field "tracker_item" "cycle_id") "Assigned cycle identifier",
  label (.input "tracker_sync_issue_assignee" "assignment") "Current issue assignment",
  label (.input "tracker_sync_issue_cycle" "assignment") "Current cycle assignment",
  { subject := .command "tracker_sync_issue_assignee"
    purpose := "Copy an existing assignee to its issue for issue filters." },
  { subject := .command "tracker_sync_issue_cycle"
    purpose := "Copy an existing cycle to its issue for issue filters." },
  label (.field "tracker_item" "open_blocker_count") "Open blockers" "issues",
  { subject := .total "tracker_item" "open_blocker_count"
    purpose := "Count active blocking links from issues that are unfinished or deleted." },
  label (.field "tracker_shared_view" "expression") "Advanced issue filter expression",
  { subject := .command "tracker_create_structured_shared_view"
    purpose := "Save a typed issue filter as a workspace-visible view owned by its creator." },
  { subject := .command "tracker_update_structured_shared_view"
    purpose := "Replace an owned shared view's filter expression at the displayed revision." },
  label (.input "tracker_create_structured_shared_view" "root") "Tracker workspace",
  { subject := .input "tracker_create_structured_shared_view" "request_hash"
    label := "Original view request fingerprint" },
  label (.input "tracker_create_structured_shared_view" "name") "View name",
  label (.input "tracker_create_structured_shared_view" "description") "View description",
  { subject := .input "tracker_create_structured_shared_view" "display_order"
    label := "View display order"
    unit := some "position" },
  label (.input "tracker_create_structured_shared_view" "team") "Issue team",
  label (.input "tracker_create_structured_shared_view" "team_context") "Show the view in the team",
  { subject := .input "tracker_create_structured_shared_view" "expression"
    label := "Validated advanced issue filter" },
  label (.input "tracker_update_structured_shared_view" "root") "Tracker workspace",
  label (.input "tracker_update_structured_shared_view" "view") "Saved issue view",
  { subject := .input "tracker_update_structured_shared_view" "expected_revision"
    label := "Last seen revision"
    unit := some "revisions" },
  { subject := .input "tracker_update_structured_shared_view" "request_hash"
    label := "Original view request fingerprint" },
  label (.input "tracker_update_structured_shared_view" "name") "View name",
  label (.input "tracker_update_structured_shared_view" "description") "View description",
  { subject := .input "tracker_update_structured_shared_view" "display_order"
    label := "View display order"
    unit := some "position" },
  label (.input "tracker_update_structured_shared_view" "team") "Issue team",
  label (.input "tracker_update_structured_shared_view" "team_context") "Show the view in the team",
  { subject := .input "tracker_update_structured_shared_view" "expression"
    label := "Validated advanced issue filter" }]

/-! ## Flows -/

def flows : List Flow := [
  { id := "edit_team_workflow_state"
    name := "Edit a workflow state"
    sentence := "Save a workflow state's name, color or description."
    main := false
    starts := .actor "tracker_member"
    ends := [.field "tracker_state" "name", .field "tracker_state" "color",
        .field "tracker_state" "description"]
    decisions := ["tracker_edit_workflow_state_name", "tracker_edit_workflow_state_color",
        "tracker_edit_workflow_state_description"] }]

end Administration

end Curvier
