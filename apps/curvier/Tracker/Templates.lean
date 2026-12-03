import Tracker.Planning

/-!
# Shared views, cycle completion and templates

Views shared with the workspace, completing a cycle and carrying its unfinished issues over,
and issue templates.
-/

open Memex Memex.KernelApp Memex.KernelAppStd Memex.DerivedTypes

namespace Curvier

/-! Expressions and checks that several commands share. -/

def sharedViewEmptyName : Check :=
  check "shared_view_empty_name" "Enter a view name." (fieldIsNot "input.name" "")

def sharedViewTeamScope : Expr := either (neg (f "input.team_context")) (isSet (f "input.team"))

def sharedViewContextMissing : Check :=
  check "shared_view_context_missing" "Choose a team for the team view." sharedViewTeamScope

def sharedViewTeamWorkspace : Check :=
  check "shared_view_team_workspace" "Choose a team in this workspace." labelTeamAllowed

def sharedViewTeamDeleted : Check :=
  check "shared_view_team_deleted" "Choose an active team." (neg (f "t.deleted"))

def sharedViewScalarChoice : Expr :=
  neg (both (isSet (f "input.status")) (isSet (f "input.priority")))

def sharedViewOneScalar : Check :=
  check "shared_view_one_scalar" "Choose a status or a priority." sharedViewScalarChoice

def sharedViewScalarPresent : Expr := either (isSet (f "input.status")) (isSet (f "input.priority"))

def sharedViewDateOrHierarchyPresent : Expr :=
  either (isSet (f "input.has_due_date")) (isSet (f "input.subissue"))

def sharedViewScalarSeparate : Expr :=
  neg (both sharedViewScalarPresent sharedViewDateOrHierarchyPresent)

def sharedViewScalarStandalone : Check :=
  check "shared_view_scalar_standalone" "Use status or priority without date or hierarchy filters."
    sharedViewScalarSeparate

def sharedViewOrderRange : Check :=
  check "shared_view_order_range" "Choose a supported display order."
    (lt (f "input.display_order") (int 1000001))

def sharedViewOrderLowerBound : Check :=
  check "shared_view_order_lower_bound" "Choose a supported display order."
    (lt (int (-1000001)) (f "input.display_order"))

def sharedViewWrongWorkspace : Check :=
  check "shared_view_wrong_workspace" "Choose a view in this workspace."
    (eq (f "v.root") (f "r.id"))

def sharedViewWrongOwner : Check :=
  check "shared_view_wrong_owner" "Only the view owner can change it."
    (eq (f "v.owner_id") (f "actor"))

def sharedViewDeleted : Check :=
  check "shared_view_deleted" "Choose an active view." (neg (f "v.deleted"))

def sharedViewRevisionConflict : Check :=
  check "shared_view_revision_conflict" "Reload the current definition before changing it."
    (eq (f "v.revision") (f "input.expected_revision"))

def sharedViewRevisionExhausted : Check :=
  check "shared_view_revision_exhausted" "This definition cannot accept another revision."
    (lt (f "v.revision") (int 9223372036854775807))

def issueViewContextualUpdateRequired : Check :=
  check "issue_view_contextual_update_required"
    "Use a contextual update or move the view to team or workspace."
    (neg (isSet (f "v.context")))

def viewResultKindChanged : Check :=
  check "view_result_kind_changed" "Keep the view's list kind when editing."
    (neg (isSet (f "v.result_kind")))

def cycleAlreadyCompleted : Check :=
  check "cycle_already_completed" "Choose an open cycle." (neg (isSet (f "c.completed_at")))

def cycleNotStarted : Check :=
  check "cycle_not_started" "Wait until the cycle has started."
    (neg (lt (f "now") (f "c.starts_at")))

def cycleCompletionScopeChanged : Check :=
  check "cycle_completion_scope_changed" "Reload the cycle before completing it."
    (eq (f "input.scope") (f "c.active_scope"))

def cycleCompletionDoneChanged : Check :=
  check "cycle_completion_done_changed" "Reload the cycle before completing it."
    (eq (f "input.done") (f "c.done_scope"))

def cycleCompletionCanceledChanged : Check :=
  check "cycle_completion_canceled_changed" "Reload the cycle before completing it."
    (eq (f "input.canceled") (f "c.canceled_scope"))

def wrongCycleCompletionPlan : Check :=
  check "wrong_cycle_completion_plan" "Use the completion plan for this cycle."
    (eq (f "p.cycle") (f "c.id"))

def wrongCycleAssignment : Check :=
  check "wrong_cycle_assignment" "Reload the issue's cycle assignment."
    (eq (f "a.cycle") (f "c.id"))

def wrongRolloverAssignmentTeam : Check :=
  check "wrong_rollover_assignment_team" "Choose an assignment on this team."
    (eq (f "a.team") (f "t.id"))

def wrongRolloverIssueTeam : Check :=
  check "wrong_rollover_issue_team" "Choose an issue on this team." (eq (f "i.team") (f "t.id"))

def wrongRolloverTeam : Check :=
  check "wrong_rollover_team" "Choose the next cycle on this team." (eq (f "n.team") (f "t.id"))

def wrongRolloverCycle : Check :=
  check "wrong_rollover_cycle" "Choose the immediate next cycle for rollover."
    (eq (f "n.number") (plus "c.number" (int 1)))

def closedRolloverCycle : Check :=
  check "closed_rollover_cycle" "Choose an open cycle for rollover."
    (neg (isSet (f "n.completed_at")))

def fullRolloverCycle : Check :=
  check "full_rollover_cycle" "Make room in the next cycle before rolling issues over."
    (lt (f "n.scope") (int 1000))

def unfinishedCycleIssue : Expr :=
  neg (either (fieldIs "i.status" "done") (fieldIs "i.status" "canceled"))

def finishedRolloverIssue : Check :=
  check "finished_rollover_issue" "Keep completed and canceled issues in their original cycle."
    unfinishedCycleIssue

def nextCycleRolloverActive : Check :=
  check "cycle_rollover_active" "Resume the existing cycle rollover." (neg (isSet (f "n.rollover")))

def unfinishedCycleIssues : Check :=
  check "unfinished_cycle_issues" "Roll unfinished issues into the next cycle before completing."
    (eq (f "c.active_scope") (plus "c.done_scope" (f "c.canceled_scope")))

def emptyTemplateName : Check :=
  check "empty_template_name" "Enter a template name." (fieldIsNot "input.name" "")

def templateTeamInRoot : Expr := either (neg (isSet (f "t.id"))) (eq (f "t.root") (f "r.id"))

def templateTeamWorkspace : Check :=
  check "template_team_workspace" "Choose a team in this workspace." templateTeamInRoot

def templateTeamDeleted : Check :=
  check "template_team_deleted" "Choose an active team." (neg (f "t.deleted"))

def templateStateOnTeam : Expr :=
  either (neg (isSet (f "input.state"))) (eq (f "s.team") (f "t.id"))

def templateStateTeam : Check :=
  check "template_state_team" "Choose a workflow state from the template's team."
    templateStateOnTeam

def templateStateInactive : Check :=
  check "template_state_inactive" "Choose an active, ordinary workflow state."
    trackerEditStateAllowed

def templateWorkspace : Check :=
  check "template_workspace" "Choose a template in this workspace." (eq (f "p.root") (f "r.id"))

def favoriteVersionMatches : Expr := eq (f "p.revision") (f "input.expected_revision")

def favoriteVersionAvailable : Expr := lt (f "p.revision") (int 9223372036854775807)

def templateRevisionExhausted : Check :=
  check "template_revision_exhausted" "This template cannot accept another revision."
    favoriteVersionAvailable

def templateDeleted : Check :=
  check "template_deleted" "Restore this template from Trash first."
    (neg (isSet (f "p.deleted_at")))

def originTemplateWorkspace : Check :=
  check "template_workspace" "Choose a template in this workspace."
    (eq (f "origin.root") (f "r.id"))

def teamlessTemplateIssue : Check :=
  check "template_issue_team" "Create this issue in the template's team."
    (neg (isSet (f "origin.team")))

def templateOriginRevisionInvalid : Check :=
  check "template_origin_revision_invalid" "Apply a template revision that exists."
    (lt (int 0) (f "input.template_revision"))

def templateOriginRevisionFuture : Check :=
  check "template_origin_revision_future" "Reload the template before drafting this issue."
    (neg (lt (f "origin.revision") (f "input.template_revision")))

def originTemplateDeleted : Check :=
  check "template_deleted" "Restore this template from Trash first."
    (neg (isSet (f "origin.deleted_at")))

def initialDescriptionSupplied : Check :=
  check "initial_description_supplied" "Send a description, using empty text to leave it blank."
    (isSet (f "input.description"))

def templateMatchesIssueTeam : Expr :=
  either (neg (isSet (f "origin.team"))) (eq (f "origin.team") (f "t.id"))

def templateIssueTeam : Check :=
  check "template_issue_team" "Create this issue in the template's team." templateMatchesIssueTeam

namespace Templates

/-! ## Record types -/

def trackerSharedView : RecordType where
  id := "tracker_shared_view"
  fields := [ref "root" "tracker_root", fld "owner_id" .uuid true, fld "name" .str true,
    fld "description" .text true, fld "display_order" .int true, ref "team" "tracker_team" false,
    fld "team_context" .bool true,
    choice "status" ["backlog", "todo", "in_progress", "in_review", "done", "canceled"] false,
    fld "priority" .int, fld "has_due_date" .bool, fld "subissue" .bool, fld "revision" .int true,
    fld "deleted" .bool true, fld "created_at" .timestamp true, fld "updated_at" .timestamp true,
    fld "expression" .text, ref "context" "tracker_item" false,
    choice "context_kind" ["project", "initiative"] false,
    choice "result_kind" ["project", "initiative"] false]
  queryable := ["result_kind", "context", "team_context", "team", "display_order", "name"]

def trackerCycleCompletion : RecordType where
  id := "tracker_cycle_completion"
  fields := [ref "cycle" "tracker_cycle", fld "plan" .text true, choice "trigger" ["ended"] false]

def trackerIssueTemplate : RecordType where
  id := "tracker_issue_template"
  fields := [ref "root" "tracker_root", ref "team" "tracker_team" false, fld "name" .str true,
    fld "title" .str true, fld "description" .markdown true, fld "priority" .int true,
    ref "state" "tracker_state" false, fld "revision" .int true, fld "created_at" .timestamp true,
    fld "updated_at" .timestamp true, ref "trash" "tracker_template_deletion" false,
    fld "deleted_at" .timestamp]

def types : List RecordType := [trackerSharedView, trackerCycleCompletion, trackerIssueTemplate]

/-! ## Counts -/

def rollups : List RelationRollup := [
  { id := "tracker_cycle_active_scope"
    targetType := "tracker_cycle"
    generation := 1
    outputField := "active_scope"
    sourceType := "tracker_cycle_assignment"
    sourceGeneration := 1
    relationField := "cycle"
    operation := .count
    filter := some (both (both (fieldIs "item.kind" "issue") (neg (f "item.deleted")))
        (.lit (.bool true)))
    hop := some { field := "item"
                  type := "tracker_item"
                  reads := ["kind", "deleted", "status"]
                  budget := 1
                  code := "multiple_cycle_assignments"
                  reason := "Reconcile the issue's cycle assignment before changing it." } },
  { id := "tracker_cycle_done_scope"
    targetType := "tracker_cycle"
    generation := 1
    outputField := "done_scope"
    sourceType := "tracker_cycle_assignment"
    sourceGeneration := 1
    relationField := "cycle"
    operation := .count
    filter := some (both (both (fieldIs "item.kind" "issue") (neg (f "item.deleted")))
        (fieldIs "item.status" "done"))
    hop := some { field := "item"
                  type := "tracker_item"
                  reads := ["kind", "deleted", "status"]
                  budget := 1
                  code := "multiple_cycle_assignments"
                  reason := "Reconcile the issue's cycle assignment before changing it." } },
  { id := "tracker_cycle_canceled_scope"
    targetType := "tracker_cycle"
    generation := 1
    outputField := "canceled_scope"
    sourceType := "tracker_cycle_assignment"
    sourceGeneration := 1
    relationField := "cycle"
    operation := .count
    filter := some (both (both (fieldIs "item.kind" "issue") (neg (f "item.deleted")))
        (fieldIs "item.status" "canceled"))
    hop := some { field := "item"
                  type := "tracker_item"
                  reads := ["kind", "deleted", "status"]
                  budget := 1
                  code := "multiple_cycle_assignments"
                  reason := "Reconcile the issue's cycle assignment before changing it." } }]

/-! ## Commands -/

def trackerCreateSharedView : Command where
  name := "tracker_create_shared_view"
  roles := ["owner", "admin", "member"]
  params := [refParam "root" "tracker_root", param "request_hash" .str, param "name" .str,
    param "description" .text, param "display_order" .int, refParam "team" "tracker_team" false,
    param "team_context" .bool, param "status" .str false, param "priority" .int false,
    param "has_due_date" .bool false, param "subissue" .bool false]
  bindings := [bindInput "r" "tracker_root" "root",
    bindInput "t" "tracker_team" "team" (optional := true)]
  checks := [sharedViewEmptyName, sharedViewContextMissing, sharedViewTeamWorkspace,
    sharedViewTeamDeleted, sharedViewOneScalar, sharedViewScalarStandalone, invalidPriority,
    sharedViewOrderRange, sharedViewOrderLowerBound]
  effects := [
    .create "v" "tracker_shared_view" [("root", f "r.id"), ("owner_id", f "actor"),
      ("revision", int 1), ("deleted", .lit (.bool false)), ("created_at", f "now"),
      ("updated_at", f "now"), ("name", f "input.name"), ("description", f "input.description"),
      ("display_order", f "input.display_order"), ("team", f "input.team"),
      ("team_context", f "input.team_context"), ("status", f "input.status"),
      ("priority", f "input.priority"), ("has_due_date", f "input.has_due_date"),
      ("subissue", f "input.subissue")]]

def trackerUpdateSharedView : Command where
  name := "tracker_update_shared_view"
  roles := ["owner", "admin", "member"]
  params := [refParam "root" "tracker_root", refParam "view" "tracker_shared_view",
    param "expected_revision" .int, param "request_hash" .str, param "name" .str,
    param "description" .text, param "display_order" .int, refParam "team" "tracker_team" false,
    param "team_context" .bool, param "status" .str false, param "priority" .int false,
    param "has_due_date" .bool false, param "subissue" .bool false]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "v" "tracker_shared_view" "view",
    bindInput "t" "tracker_team" "team" (optional := true)]
  checks := [sharedViewWrongWorkspace, sharedViewWrongOwner, sharedViewDeleted,
    sharedViewRevisionConflict, sharedViewRevisionExhausted, sharedViewEmptyName,
    sharedViewContextMissing, sharedViewTeamWorkspace, sharedViewTeamDeleted, sharedViewOneScalar,
    sharedViewScalarStandalone, invalidPriority, sharedViewOrderRange, sharedViewOrderLowerBound,
    check "shared_view_structured_update_required"
      "Use tracker_update_structured_shared_view with a validated expression to change this view."
      (neg (isSet (f "v.expression"))),
    issueViewContextualUpdateRequired, viewResultKindChanged]
  effects := [
    .update "v" [("updated_at", f "now"), ("revision", plus "v.revision" (int 1)),
      ("name", f "input.name"), ("description", f "input.description"),
      ("display_order", f "input.display_order"), ("team", f "input.team"),
      ("team_context", f "input.team_context"), ("status", f "input.status"),
      ("priority", f "input.priority"), ("has_due_date", f "input.has_due_date"),
      ("subissue", f "input.subissue")]]

def trackerDeleteSharedView : Command where
  name := "tracker_delete_shared_view"
  roles := ["owner", "admin", "member"]
  params := [refParam "root" "tracker_root", refParam "view" "tracker_shared_view",
    param "expected_revision" .int, param "request_hash" .str]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "v" "tracker_shared_view" "view"]
  checks := [sharedViewWrongWorkspace, sharedViewWrongOwner, sharedViewDeleted,
    sharedViewRevisionConflict, sharedViewRevisionExhausted]
  effects := [
    .update "v" [("updated_at", f "now"), ("revision", plus "v.revision" (int 1)),
      ("deleted", .lit (.bool true))]]

def trackerRecordCycleCompletion : Command where
  name := "tracker_record_cycle_completion"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "cycle" "tracker_cycle", param "plan" .text,
    param "scope" .int, param "done" .int, param "canceled" .int]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "c" "tracker_cycle" "cycle",
    bindField "t" "tracker_team" "c" "team"]
  checks := [deletedCycleTeam, wrongCycleWorkspace, cycleAlreadyCompleted, cycleNotStarted,
    cycleCompletionScopeChanged, cycleCompletionDoneChanged, cycleCompletionCanceledChanged,
    cycleRolloverActive]
  effects := [
    .create "receipt" "tracker_cycle_completion" [("cycle", f "c.id"), ("plan", f "input.plan")]]

def trackerRollCycleIssue : Command where
  name := "tracker_roll_cycle_issue"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "cycle" "tracker_cycle",
    refParam "next" "tracker_cycle", refParam "assignment" "tracker_cycle_assignment",
    refParam "receipt" "tracker_cycle_completion"]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "c" "tracker_cycle" "cycle",
    bindField "t" "tracker_team" "c" "team", bindInput "p" "tracker_cycle_completion" "receipt",
    bindInput "a" "tracker_cycle_assignment" "assignment", bindField "i" "tracker_item" "a" "item",
    bindInput "n" "tracker_cycle" "next"]
  checks := [deletedCycleTeam, wrongCycleWorkspace, cycleAlreadyCompleted, cycleNotStarted,
    wrongCycleCompletionPlan, notAnActiveIssue, wrongCycleAssignment, wrongRolloverAssignmentTeam,
    wrongRolloverIssueTeam, wrongRolloverTeam, wrongRolloverCycle, closedRolloverCycle,
    fullRolloverCycle, finishedRolloverIssue, cycleRolloverActive, nextCycleRolloverActive]
  effects := [.update "a" [("cycle", f "n.id"), ("cycle_id", f "n.id"), ("updated_at", f "now")]]

def trackerFinishCycle : Command where
  name := "tracker_finish_cycle"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "cycle" "tracker_cycle",
    refParam "receipt" "tracker_cycle_completion"]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "c" "tracker_cycle" "cycle",
    bindField "t" "tracker_team" "c" "team", bindInput "p" "tracker_cycle_completion" "receipt"]
  checks := [deletedCycleTeam, wrongCycleWorkspace, cycleAlreadyCompleted, cycleNotStarted,
    wrongCycleCompletionPlan, unfinishedCycleIssues, cycleRolloverActive]
  effects := [.update "c" [("completed_at", f "now"), ("updated_at", f "now")]]

def trackerCreateIssueTemplate : Command where
  name := "tracker_create_issue_template"
  roles := ["owner", "admin", "member"]
  params := [refParam "root" "tracker_root", refParam "team" "tracker_team" false,
    param "name" .str, param "title" .str, param "description" .markdown, param "priority" .int,
    refParam "state" "tracker_state" false]
  bindings := [bindInput "r" "tracker_root" "root",
    bindInput "t" "tracker_team" "team" (optional := true),
    bindInput "s" "tracker_state" "state" (optional := true)]
  checks := [emptyTemplateName, invalidPriority, templateTeamWorkspace, templateTeamDeleted,
    templateStateTeam, templateStateInactive]
  effects := [
    .create "p" "tracker_issue_template" [("root", f "r.id"), ("team", f "t.id"),
      ("revision", int 1), ("created_at", f "now"), ("updated_at", f "now"),
      ("name", f "input.name"), ("title", f "input.title"), ("description", f "input.description"),
      ("priority", f "input.priority"), ("state", f "input.state")]]

def trackerUpdateIssueTemplate : Command where
  name := "tracker_update_issue_template"
  roles := ["owner", "admin", "member"]
  params := [refParam "root" "tracker_root", refParam "template" "tracker_issue_template",
    param "expected_revision" .int, param "name" .str, param "title" .str,
    param "description" .markdown, param "priority" .int, refParam "state" "tracker_state" false]
  bindings := [bindInput "r" "tracker_root" "root",
    bindInput "p" "tracker_issue_template" "template",
    bindField "t" "tracker_team" "p" "team" (optional := true),
    bindInput "s" "tracker_state" "state" (optional := true)]
  checks := [templateWorkspace,
    check "template_revision_conflict" "Reload the template before editing it."
      favoriteVersionMatches,
    templateRevisionExhausted, emptyTemplateName, invalidPriority, templateTeamWorkspace,
    templateTeamDeleted, templateStateTeam, templateStateInactive, templateDeleted]
  effects := [
    .update "p" [("name", f "input.name"), ("title", f "input.title"),
      ("description", f "input.description"), ("priority", f "input.priority"),
      ("state", f "input.state"), ("revision", plus "p.revision" (int 1)), ("updated_at", f "now")]]

def trackerCreateTemplateIssue : Command where
  name := "tracker_create_template_issue"
  params := [refParam "root" "tracker_root", param "title" .str, param "description" .markdown,
    param "priority" .int, param "status" .str, refParam "template" "tracker_issue_template",
    param "template_revision" .int]
  bindings := [bindInput "r" "tracker_root" "root",
    bindInput "origin" "tracker_issue_template" "template"]
  checks := [emptyTitle, invalidPriority, emptyStatus, originTemplateWorkspace,
    teamlessTemplateIssue, templateOriginRevisionInvalid, templateOriginRevisionFuture,
    originTemplateDeleted, initialDescriptionSupplied]
  effects := [.update "r" [("next_position", plus "r.next_position" (int 1))],
    .create "i" "tracker_item" [("root", f "r.id"), ("kind", str "issue"),
      ("title", f "input.title"), ("description", f "input.description"),
      ("priority", f "input.priority"), ("position", f "r.next_position"),
      ("legacy_revision", int 1), ("metadata", str emptyObject), ("deleted", .lit (.bool false)),
      ("created_at", f "now"), ("updated_at", f "now"), ("status", f "input.status"),
      ("template_id", f "origin.id"), ("template_revision", f "input.template_revision")]]

def trackerCreateTeamTemplateIssue : Command where
  name := "tracker_create_team_template_issue"
  params := [refParam "root" "tracker_root", param "title" .str, param "description" .markdown,
    param "priority" .int, refParam "state" "tracker_state",
    refParam "template" "tracker_issue_template", param "template_revision" .int]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "s" "tracker_state" "state",
    bindField "t" "tracker_team" "s" "team", bindInput "origin" "tracker_issue_template" "template"]
  checks := [emptyTitle, invalidPriority, unavailableState, wrongTrackerRoot, deletedTeam,
    issueNumbersExhausted, originTemplateWorkspace, templateIssueTeam,
    templateOriginRevisionInvalid, templateOriginRevisionFuture, originTemplateDeleted,
    initialDescriptionSupplied]
  effects := [.update "r" [("next_position", plus "r.next_position" (int 1))],
    .update "t" [("next_number", plus "t.next_number" (int 1))],
    .create "i" "tracker_item" [("root", f "r.id"), ("kind", str "issue"),
      ("title", f "input.title"), ("description", f "input.description"),
      ("priority", f "input.priority"), ("position", f "r.next_position"),
      ("legacy_revision", int 1), ("metadata", str emptyObject), ("deleted", .lit (.bool false)),
      ("created_at", f "now"), ("updated_at", f "now"), ("team", f "t.id"), ("team_key", f "t.key"),
      ("number", f "t.next_number"), ("state", f "s.id"), ("status", f "s.status"),
      ("template_id", f "origin.id"), ("template_revision", f "input.template_revision")]]

def trackerCreateTemplateChildIssue : Command where
  name := "tracker_create_template_child_issue"
  params := [refParam "root" "tracker_root", param "title" .str, param "description" .markdown,
    param "priority" .int, param "status" .str, refParam "parent" "tracker_item",
    refParam "template" "tracker_issue_template", param "template_revision" .int]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "p" "tracker_item" "parent",
    bindInput "origin" "tracker_issue_template" "template"]
  checks := [emptyTitle, invalidPriority, emptyStatus, invalidIssueParent, deletedIssueParent,
    wrongParentTracker, originTemplateWorkspace, teamlessTemplateIssue,
    templateOriginRevisionInvalid, templateOriginRevisionFuture, originTemplateDeleted,
    initialDescriptionSupplied]
  effects := [.update "r" [("next_position", plus "r.next_position" (int 1))],
    .create "i" "tracker_item" [("root", f "r.id"), ("kind", str "issue"),
      ("title", f "input.title"), ("description", f "input.description"),
      ("priority", f "input.priority"), ("position", f "r.next_position"),
      ("legacy_revision", int 1), ("metadata", str emptyObject), ("deleted", .lit (.bool false)),
      ("created_at", f "now"), ("updated_at", f "now"), ("status", f "input.status"),
      ("parent_id", f "p.id"), ("template_id", f "origin.id"),
      ("template_revision", f "input.template_revision")],
    .create "edge" "tracker_placement" [("item", f "i.id"), ("anchor", f "p.id"),
      ("position", f "r.next_position"), ("direct", .lit (.bool true))]]

def trackerCreateTeamTemplateChildIssue : Command where
  name := "tracker_create_team_template_child_issue"
  params := [refParam "root" "tracker_root", param "title" .str, param "description" .markdown,
    param "priority" .int, refParam "state" "tracker_state", refParam "parent" "tracker_item",
    refParam "template" "tracker_issue_template", param "template_revision" .int]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "s" "tracker_state" "state",
    bindField "t" "tracker_team" "s" "team", bindInput "p" "tracker_item" "parent",
    bindInput "origin" "tracker_issue_template" "template"]
  checks := [emptyTitle, invalidPriority, unavailableState, wrongTrackerRoot, deletedTeam,
    issueNumbersExhausted, invalidIssueParent, deletedIssueParent, wrongParentTracker,
    originTemplateWorkspace, templateIssueTeam, templateOriginRevisionInvalid,
    templateOriginRevisionFuture, originTemplateDeleted, initialDescriptionSupplied]
  effects := [.update "r" [("next_position", plus "r.next_position" (int 1))],
    .update "t" [("next_number", plus "t.next_number" (int 1))],
    .create "i" "tracker_item" [("root", f "r.id"), ("kind", str "issue"),
      ("title", f "input.title"), ("description", f "input.description"),
      ("priority", f "input.priority"), ("position", f "r.next_position"),
      ("legacy_revision", int 1), ("metadata", str emptyObject), ("deleted", .lit (.bool false)),
      ("created_at", f "now"), ("updated_at", f "now"), ("team", f "t.id"), ("team_key", f "t.key"),
      ("number", f "t.next_number"), ("state", f "s.id"), ("status", f "s.status"),
      ("parent_id", f "p.id"), ("template_id", f "origin.id"),
      ("template_revision", f "input.template_revision")],
    .create "edge" "tracker_placement" [("item", f "i.id"), ("anchor", f "p.id"),
      ("position", f "r.next_position"), ("direct", .lit (.bool true))]]

def commands : List Command := [
  trackerCreateSharedView, trackerUpdateSharedView, trackerDeleteSharedView,
  trackerRecordCycleCompletion, trackerRollCycleIssue, trackerFinishCycle,
  trackerCreateIssueTemplate, trackerUpdateIssueTemplate, trackerCreateTemplateIssue,
  trackerCreateTeamTemplateIssue, trackerCreateTemplateChildIssue,
  trackerCreateTeamTemplateChildIssue]

/-! ## Views -/

def trackerSharedViewsView : View where
  name := "tracker_shared_views"
  root := "tracker_root"
  member := "tracker_shared_view"
  relation := "root"
  select := neg (f "member.deleted")
  reason := str "workspace-shared issue view"
  sort := [{ field := "display_order" }, { field := "name" }]

def trackerIssueTemplatesView : View where
  name := "tracker_issue_templates"
  root := "tracker_root"
  member := "tracker_issue_template"
  relation := "root"
  reason := str "issue template"
  sort := [{ field := "created_at" }]

def views : List View := [trackerSharedViewsView, trackerIssueTemplatesView]

/-! ## Conditions -/

def conditions : List Condition := [
  { id := "shared_view_team_scope"
    meaning := "A team context names a team."
    holds := .expr sharedViewTeamScope
    examples := [{ env := [("input.team_context", .bool false)], holds := true },
        { env := [("input.team_context", .bool true)], holds := false }]
    question := "Does the view name a team when it uses team context?" },
  { id := "shared_view_team_in_workspace"
    meaning := "An optional team belongs to the selected workspace."
    holds := .expr labelTeamAllowed
    examples := [{ env := [], holds := true },
        { env := [("input.team", .str "team"), ("t.root", .str "far"), ("r.id", .str "home")]
          holds := false }]
    question := "Does the team belong to the workspace?" },
  { id := "shared_view_scalar_choice"
    meaning := "A view may filter by status or priority, with at most one of those properties."
    holds := .expr sharedViewScalarChoice
    examples := [{ env := [("input.status", .str "todo")], holds := true },
        { env := [("input.status", .str "todo"), ("input.priority", .int 1)], holds := false }]
    question := "Did the caller choose at most one scalar filter?" },
  { id := "shared_view_scalar_present"
    meaning := "The definition selects a status or priority."
    holds := .expr sharedViewScalarPresent
    examples := [{ env := [("input.priority", .int 0)], holds := true },
        { env := [], holds := false }]
    question := "Does the definition have a scalar filter?" },
  { id := "shared_view_date_or_hierarchy_present"
    meaning := "The definition filters by due-date presence or issue hierarchy."
    holds := .expr sharedViewDateOrHierarchyPresent
    examples := [{ env := [("input.has_due_date", .bool false)], holds := true },
        { env := [], holds := false }]
    question := "Does the definition use a date or hierarchy filter?" },
  { id := "shared_view_scalar_separate"
    meaning := "A status or priority filter is separate from date and hierarchy filters."
    holds := .expr sharedViewScalarSeparate
    examples := [
        { env := [("input.has_due_date", .bool false), ("input.subissue", .bool true)]
          holds := true },
        { env := [("input.priority", .int 2), ("input.has_due_date", .bool false)], holds := false }]
    question := "Can the chosen filters run together?" },
  { id := "unfinished_cycle_issue"
    meaning := "An unfinished issue is neither Done nor Canceled."
    holds := .expr unfinishedCycleIssue
    examples := [{ env := [("i.status", .str "in_progress")], holds := true },
        { env := [("i.status", .str "done")], holds := false },
        { env := [("i.status", .str "canceled")], holds := false }]
    question := "Does the issue still need work?" },
  { id := "template_team_in_root"
    meaning := "An optional template team belongs to the workspace."
    holds := .expr templateTeamInRoot
    examples := [{ env := [], holds := true },
        { env := [("t.id", .str "team"), ("t.root", .str "other"), ("r.id", .str "home")]
          holds := false }]
    question := "Does the selected team belong to the workspace?" },
  { id := "template_state_on_team"
    meaning := "A preset workflow state belongs to the template team."
    holds := .expr templateStateOnTeam
    examples := [{ env := [], holds := true },
        { env := [("input.state", .str "state"), ("s.team", .str "other"), ("t.id", .str "team")]
          holds := false }]
    question := "Can the template preset the selected workflow state?" },
  { id := "template_matches_issue_team"
    meaning := "A team template applies within its own team."
    holds := .expr templateMatchesIssueTeam
    examples := [{ env := [], holds := true },
        { env := [("origin.team", .str "other"), ("t.id", .str "team")], holds := false }]
    question := "Can this template be used in the chosen team?" }]

/-! ## Labels and purposes -/

def notes : List Note := [
  label (.field "tracker_shared_view" "root") "Tracker workspace",
  label (.field "tracker_shared_view" "owner_id") "View owner",
  label (.field "tracker_shared_view" "name") "View name",
  label (.field "tracker_shared_view" "description") "View description",
  label (.field "tracker_shared_view" "display_order") "View display order" "position",
  label (.field "tracker_shared_view" "team") "Issue team",
  label (.field "tracker_shared_view" "team_context") "Show the view in the team",
  label (.field "tracker_shared_view" "status") "Issue status",
  label (.field "tracker_shared_view" "priority") "Issue priority" "position",
  label (.field "tracker_shared_view" "has_due_date") "Due date present",
  label (.field "tracker_shared_view" "subissue") "Issue is a sub-issue",
  label (.field "tracker_shared_view" "revision") "View revision" "revisions",
  label (.field "tracker_shared_view" "deleted") "View deleted",
  label (.field "tracker_shared_view" "created_at") "View creation time",
  label (.field "tracker_shared_view" "updated_at") "View last change",
  label (.input "tracker_create_shared_view" "root") "Tracker workspace",
  label (.input "tracker_create_shared_view" "request_hash") "Original view request fingerprint",
  label (.input "tracker_create_shared_view" "name") "View name",
  label (.input "tracker_create_shared_view" "description") "View description",
  label (.input "tracker_create_shared_view" "display_order") "View display order" "position",
  label (.input "tracker_create_shared_view" "team") "Issue team",
  label (.input "tracker_create_shared_view" "team_context") "Show the view in the team",
  label (.input "tracker_create_shared_view" "status") "Issue status",
  label (.input "tracker_create_shared_view" "priority") "Issue priority" "position",
  label (.input "tracker_create_shared_view" "has_due_date") "Due date present",
  label (.input "tracker_create_shared_view" "subissue") "Issue is a sub-issue",
  label (.input "tracker_update_shared_view" "root") "Tracker workspace",
  label (.input "tracker_update_shared_view" "view") "Saved issue view",
  label (.input "tracker_update_shared_view" "expected_revision") "Last seen revision" "revisions",
  label (.input "tracker_update_shared_view" "request_hash") "Original view request fingerprint",
  label (.input "tracker_update_shared_view" "name") "View name",
  label (.input "tracker_update_shared_view" "description") "View description",
  label (.input "tracker_update_shared_view" "display_order") "View display order" "position",
  label (.input "tracker_update_shared_view" "team") "Issue team",
  label (.input "tracker_update_shared_view" "team_context") "Show the view in the team",
  label (.input "tracker_update_shared_view" "status") "Issue status",
  label (.input "tracker_update_shared_view" "priority") "Issue priority" "position",
  label (.input "tracker_update_shared_view" "has_due_date") "Due date present",
  label (.input "tracker_update_shared_view" "subissue") "Issue is a sub-issue",
  label (.input "tracker_delete_shared_view" "root") "Tracker workspace",
  label (.input "tracker_delete_shared_view" "view") "Saved issue view",
  label (.input "tracker_delete_shared_view" "expected_revision") "Last seen revision" "revisions",
  label (.input "tracker_delete_shared_view" "request_hash") "Original view request fingerprint",
  purpose (.view "tracker_shared_views") "Read the workspace's shared issue views in display order.",
  { subject := .command "tracker_create_shared_view"
    purpose := "Save a workspace-visible issue view owned by its creator." },
  { subject := .command "tracker_update_shared_view"
    purpose := "Change an owned shared view at the displayed revision." },
  { subject := .command "tracker_delete_shared_view"
    purpose := "Remove an owned shared view and retain its definition." },
  label (.field "tracker_cycle_completion" "cycle") "Completed cycle",
  label (.field "tracker_cycle_completion" "plan") "Exact completion plan",
  label (.field "tracker_cycle" "active_scope") "Active assigned issues" "issues",
  label (.field "tracker_cycle" "done_scope") "Completed assigned issues" "issues",
  label (.field "tracker_cycle" "canceled_scope") "Canceled assigned issues" "issues",
  purpose (.total "tracker_cycle" "active_scope") "Count active issues assigned to the cycle.",
  purpose (.total "tracker_cycle" "done_scope") "Count active cycle issues in the Done status.",
  { subject := .total "tracker_cycle" "canceled_scope"
    purpose := "Count active cycle issues in the Canceled status." },
  { subject := .command "tracker_record_cycle_completion"
    purpose := "Capture the cycle progress and exact retry plan before rollover." },
  { subject := .command "tracker_roll_cycle_issue"
    purpose := "Move an unfinished issue into the immediate next open cycle." },
  { subject := .command "tracker_finish_cycle"
    purpose := "Complete a started cycle after verifying no unfinished issue remains." },
  label (.input "tracker_record_cycle_completion" "root") "Tracker workspace",
  label (.input "tracker_record_cycle_completion" "cycle") "cycle",
  label (.input "tracker_record_cycle_completion" "plan") "plan",
  label (.input "tracker_record_cycle_completion" "scope") "scope" "revisions",
  label (.input "tracker_record_cycle_completion" "done") "done" "revisions",
  label (.input "tracker_record_cycle_completion" "canceled") "canceled" "revisions",
  label (.input "tracker_roll_cycle_issue" "root") "Tracker workspace",
  label (.input "tracker_roll_cycle_issue" "cycle") "cycle",
  label (.input "tracker_roll_cycle_issue" "next") "next",
  label (.input "tracker_roll_cycle_issue" "assignment") "assignment",
  label (.input "tracker_roll_cycle_issue" "receipt") "receipt",
  label (.input "tracker_finish_cycle" "root") "Tracker workspace",
  label (.input "tracker_finish_cycle" "cycle") "cycle",
  label (.input "tracker_finish_cycle" "receipt") "receipt",
  label (.field "tracker_issue_template" "root") "Tracker workspace",
  label (.field "tracker_issue_template" "team") "Template team",
  label (.field "tracker_issue_template" "name") "Template name",
  label (.field "tracker_issue_template" "title") "Issue title",
  label (.field "tracker_issue_template" "description") "Issue description",
  label (.field "tracker_issue_template" "priority") "Issue priority" "priority levels",
  label (.field "tracker_issue_template" "state") "Workflow state",
  label (.field "tracker_issue_template" "revision") "Template revision" "revisions",
  label (.field "tracker_issue_template" "created_at") "Template creation time",
  label (.field "tracker_issue_template" "updated_at") "Template last change",
  label (.field "tracker_item" "template_id") "Originating issue template",
  label (.field "tracker_item" "template_revision") "Revision used to draft the issue" "revisions",
  { subject := .view "tracker_issue_templates"
    purpose := "Read the workspace and team issue template definitions." },
  label (.input "tracker_create_issue_template" "root") "Tracker workspace",
  label (.input "tracker_create_issue_template" "team") "Template team",
  label (.input "tracker_create_issue_template" "name") "Template name",
  label (.input "tracker_create_issue_template" "title") "Issue title",
  label (.input "tracker_create_issue_template" "description") "Issue description",
  label (.input "tracker_create_issue_template" "priority") "Issue priority" "priority levels",
  label (.input "tracker_create_issue_template" "state") "Workflow state",
  purpose (.command "tracker_create_issue_template") "Create an issue template in a fixed scope.",
  label (.input "tracker_update_issue_template" "root") "Tracker workspace",
  label (.input "tracker_update_issue_template" "template") "Issue template",
  { subject := .input "tracker_update_issue_template" "expected_revision"
    label := "Last seen revision"
    unit := some "revisions" },
  label (.input "tracker_update_issue_template" "name") "Template name",
  label (.input "tracker_update_issue_template" "title") "Issue title",
  label (.input "tracker_update_issue_template" "description") "Issue description",
  label (.input "tracker_update_issue_template" "priority") "Issue priority" "priority levels",
  label (.input "tracker_update_issue_template" "state") "Workflow state",
  purpose (.command "tracker_update_issue_template") "Change a template without moving its scope.",
  label (.input "tracker_create_template_issue" "root") "Tracker workspace",
  label (.input "tracker_create_template_issue" "title") "Issue title",
  label (.input "tracker_create_template_issue" "description") "Issue description",
  label (.input "tracker_create_template_issue" "priority") "Issue priority" "priority levels",
  label (.input "tracker_create_template_issue" "status") "Issue status",
  label (.input "tracker_create_template_issue" "template") "Issue template",
  { subject := .input "tracker_create_template_issue" "template_revision"
    label := "Revision used to draft the issue"
    unit := some "revisions" },
  { subject := .command "tracker_create_template_issue"
    purpose := "Create an issue while keeping the template revision used to draft it." },
  label (.input "tracker_create_team_template_issue" "root") "Tracker workspace",
  label (.input "tracker_create_team_template_issue" "title") "Issue title",
  label (.input "tracker_create_team_template_issue" "description") "Issue description",
  label (.input "tracker_create_team_template_issue" "priority") "Issue priority" "priority levels",
  label (.input "tracker_create_team_template_issue" "state") "Workflow state",
  label (.input "tracker_create_team_template_issue" "template") "Issue template",
  { subject := .input "tracker_create_team_template_issue" "template_revision"
    label := "Revision used to draft the issue"
    unit := some "revisions" },
  { subject := .command "tracker_create_team_template_issue"
    purpose := "Create an issue while keeping the template revision used to draft it." },
  label (.input "tracker_create_template_child_issue" "root") "Tracker workspace",
  label (.input "tracker_create_template_child_issue" "title") "Issue title",
  label (.input "tracker_create_template_child_issue" "description") "Issue description",
  label (.input "tracker_create_template_child_issue" "priority") "Issue priority" "priority levels",
  label (.input "tracker_create_template_child_issue" "status") "Issue status",
  label (.input "tracker_create_template_child_issue" "parent") "Issue placement",
  label (.input "tracker_create_template_child_issue" "template") "Issue template",
  { subject := .input "tracker_create_template_child_issue" "template_revision"
    label := "Revision used to draft the issue"
    unit := some "revisions" },
  { subject := .command "tracker_create_template_child_issue"
    purpose := "Create an issue while keeping the template revision used to draft it." },
  label (.input "tracker_create_team_template_child_issue" "root") "Tracker workspace",
  label (.input "tracker_create_team_template_child_issue" "title") "Issue title",
  label (.input "tracker_create_team_template_child_issue" "description") "Issue description",
  { subject := .input "tracker_create_team_template_child_issue" "priority"
    label := "Issue priority"
    unit := some "priority levels" },
  label (.input "tracker_create_team_template_child_issue" "state") "Workflow state",
  label (.input "tracker_create_team_template_child_issue" "parent") "Issue placement",
  label (.input "tracker_create_team_template_child_issue" "template") "Issue template",
  { subject := .input "tracker_create_team_template_child_issue" "template_revision"
    label := "Revision used to draft the issue"
    unit := some "revisions" },
  { subject := .command "tracker_create_team_template_child_issue"
    purpose := "Create an issue while keeping the template revision used to draft it." }]

end Templates

end Curvier
