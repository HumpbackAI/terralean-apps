import Tracker.Subscriptions

/-!
# Relation notes, rollover and contextual views

Notes on relation changes, completing ended cycles, cycle rollover and workflow archive that
resume where they stopped, and issue views that belong to a project, initiative or team.
-/

open Memex Memex.KernelApp Memex.KernelAppStd Memex.DerivedTypes

namespace Curvier

/-! Expressions and checks that several commands share. -/

def cycleHasNotEnded : Check :=
  check "cycle_has_not_ended" "Wait for the end of this cycle." (neg (lt (f "now") (f "c.ends_at")))

def cyclePreviousNumberMatches : Expr := eq (plus "previous.number" (int 1)) (f "c.number")

def cyclePreviousIsReady : Expr :=
  both (eq (f "previous.team") (f "t.id"))
    (both cyclePreviousNumberMatches (isSet (f "previous.completed_at")))

def endedCyclePredecessorReady : Expr := either (eq (f "c.number") (int 1)) cyclePreviousIsReady

def cyclePredecessorNotCompleted : Check :=
  check "cycle_predecessor_not_completed" "Complete the preceding numbered cycle first."
    endedCyclePredecessorReady

def rolloverCountMatches : Expr :=
  eq (f "input.unfinished") (.sub (f "c.active_scope") (plus "c.done_scope" (f "c.canceled_scope")))

def cycleRolloverCountChanged : Check :=
  check "cycle_rollover_count_changed" "Reload the cycle scope before starting rollover."
    rolloverCountMatches

def rolloverTargetHasCapacity : Expr := lt (plus "n.scope" (f "input.unfinished")) (int 1001)

def cycleRolloverCapacity : Check :=
  check "cycle_rollover_capacity" "Make room in the next cycle for all unfinished issues."
    rolloverTargetHasCapacity

def wrongRolloverRecord : Check :=
  check "wrong_rollover_record" "Use the rollover for this cycle." (eq (f "p.cycle") (f "c.id"))

def wrongRolloverSourceLock : Check :=
  check "wrong_rollover_source_lock" "Resume the current source cycle rollover."
    (eq (f "c.rollover") (f "p.id"))

def wrongRolloverTargetLock : Check :=
  check "wrong_rollover_target_lock" "Resume the current successor cycle rollover."
    (eq (f "n.rollover") (f "p.id"))

def workflowArchiveKeepsReservation : Expr :=
  both (eq (f "t.archive_pending") (f "a.id")) (eq (f "s.archive_pending") (f "a.id"))

def workflowArchiveReservationChanged : Check :=
  check "workflow_archive_reservation_changed" "Use this team's current workflow archive request."
    workflowArchiveKeepsReservation

def issueViewAllowedContextKind : Expr :=
  either (fieldIs "c.kind" "project") (fieldIs "c.kind" "initiative")

def issueViewContextAllowed : Check :=
  check "issue_view_context_allowed" "Choose a project or initiative." issueViewAllowedContextKind

def issueViewContextKind : Check :=
  check "issue_view_context_kind" "Choose a destination of the selected kind."
    (eq (f "c.kind") (f "input.context_kind"))

def issueViewContextWorkspace : Check :=
  check "issue_view_context_workspace" "Choose a view destination in this workspace."
    (eq (f "c.root") (f "r.id"))

def issueViewContextDeleted : Check :=
  check "issue_view_context_deleted" "Choose an active project or initiative." (neg (f "c.deleted"))

def issueViewUsesOneContext : Expr := neg (either (f "input.team_context") (isSet (f "input.team")))

def issueViewOneContext : Check :=
  check "issue_view_one_context" "Choose one project or initiative context." issueViewUsesOneContext

namespace Rollover

/-! ## Record types -/

def trackerRelationChangeNote : RecordType where
  id := "tracker_relation_change_note"
  fields := [ref "root" "tracker_root", fld "body" .text]

def trackerCycleRollover : RecordType where
  id := "tracker_cycle_rollover"
  fields := [ref "cycle" "tracker_cycle", ref "next" "tracker_cycle",
    choice "trigger" ["manual", "ended"], fld "requested_revision" .int true, fld "moved" .int true,
    fld "done" .int, fld "canceled" .int, fld "started_at" .timestamp true,
    fld "finished_at" .timestamp]
  uniques := [["cycle"]]

def types : List RecordType := [trackerRelationChangeNote, trackerCycleRollover]

/-! ## Commands -/

def trackerCreateIssueRelationWithNote : Command where
  name := "tracker_create_issue_relation_with_note"
  params := [refParam "set" "tracker_issue_relation_set", refParam "source" "tracker_item",
    refParam "target" "tracker_item", param "note" .text]
  bindings := [bindInput "g" "tracker_issue_relation_set" "set",
    bindInput "s" "tracker_item" "source", bindInput "t" "tracker_item" "target"]
  checks := [relationSourceWorkspace, relationTargetWorkspace, selfRelation, relationSourceKind,
    relationTargetKind, relationSourceDeleted, relationTargetDeleted, relationsLoading]
  effects := [
    .create "change_note" "tracker_relation_change_note" [("root", f "g.root"),
      ("body", f "input.note")],
    .create "r" "tracker_issue_relation" [("root", f "g.root"), ("source", f "s.id"),
      ("target", f "t.id"), ("kind", str "related"),
      ("source_key", .min (f "s.position") (f "t.position")),
      ("target_key", .max (f "s.position") (f "t.position")), ("active", .lit (.bool true)),
      ("revision", int 1), ("note", f "input.note"), ("created_by", f "actor"),
      ("created_at", f "now"), ("updated_at", f "now"), ("change_note", f "change_note.id")]]

def trackerRemoveIssueRelationWithNote : Command where
  name := "tracker_remove_issue_relation_with_note"
  params := [refParam "set" "tracker_issue_relation_set",
    refParam "relation" "tracker_issue_relation", param "expected_revision" .int,
    param "note" .text]
  bindings := [bindInput "g" "tracker_issue_relation_set" "set",
    bindInput "r" "tracker_issue_relation" "relation"]
  checks := [relationsLoading, relationWorkspace, relationKindReadOnly, staleRelationRevision,
    relationRemoved]
  effects := [
    .create "change_note" "tracker_relation_change_note" [("root", f "g.root"),
      ("body", f "input.note")],
    .update "r" [("active", .lit (.bool false)), ("revision", plus "r.revision" (int 1)),
      ("note", f "input.note"), ("updated_at", f "now"), ("change_note", f "change_note.id")]]

def trackerRestoreIssueRelationWithNote : Command where
  name := "tracker_restore_issue_relation_with_note"
  params := [refParam "set" "tracker_issue_relation_set",
    refParam "relation" "tracker_issue_relation", param "expected_revision" .int,
    param "note" .text]
  bindings := [bindInput "g" "tracker_issue_relation_set" "set",
    bindInput "r" "tracker_issue_relation" "relation", bindField "s" "tracker_item" "r" "source",
    bindField "t" "tracker_item" "r" "target"]
  checks := [relationsLoading, relationWorkspace, relationKindReadOnly, staleRelationRevision,
    relationActive, relationSourceDeleted, relationTargetDeleted]
  effects := [
    .create "change_note" "tracker_relation_change_note" [("root", f "g.root"),
      ("body", f "input.note")],
    .update "r" [("active", .lit (.bool true)), ("revision", plus "r.revision" (int 1)),
      ("note", f "input.note"), ("updated_at", f "now"), ("change_note", f "change_note.id")]]

def trackerRemoveBlockingRelationWithNote : Command where
  name := "tracker_remove_blocking_relation_with_note"
  params := [refParam "set" "tracker_issue_relation_set",
    refParam "relation" "tracker_issue_relation", param "expected_revision" .int,
    param "note" .text]
  bindings := [bindInput "g" "tracker_issue_relation_set" "set",
    bindInput "r" "tracker_issue_relation" "relation"]
  checks := [relationsLoading, relationWorkspace, relationNotBlocking, staleRelationRevision,
    relationRemoved]
  effects := [
    .create "change_note" "tracker_relation_change_note" [("root", f "g.root"),
      ("body", f "input.note")],
    .update "r" [("active", .lit (.bool false)), ("revision", plus "r.revision" (int 1)),
      ("note", f "input.note"), ("updated_at", f "now"), ("change_note", f "change_note.id")]]

def trackerRecordEndedCycleCompletion : Command where
  name := "tracker_record_ended_cycle_completion"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "cycle" "tracker_cycle", param "plan" .text,
    param "scope" .int, param "done" .int, param "canceled" .int,
    refParam "previous" "tracker_cycle" false]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "c" "tracker_cycle" "cycle",
    bindField "t" "tracker_team" "c" "team",
    bindInput "previous" "tracker_cycle" "previous" (optional := true)]
  checks := [deletedCycleTeam, wrongCycleWorkspace, cycleAlreadyCompleted, cycleNotStarted,
    cycleCompletionScopeChanged, cycleCompletionDoneChanged, cycleCompletionCanceledChanged,
    cycleHasNotEnded, cyclePredecessorNotCompleted, cycleRolloverActive]
  effects := [
    .create "receipt" "tracker_cycle_completion" [("cycle", f "c.id"), ("plan", f "input.plan"),
      ("trigger", str "ended")]]

def trackerBeginCycleRollover : Command where
  name := "tracker_begin_cycle_rollover"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "cycle" "tracker_cycle", param "scope" .int,
    param "done" .int, param "canceled" .int, refParam "next" "tracker_cycle",
    param "requested_revision" .int, param "unfinished" .int]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "c" "tracker_cycle" "cycle",
    bindField "t" "tracker_team" "c" "team", bindInput "n" "tracker_cycle" "next"]
  checks := [deletedCycleTeam, wrongCycleWorkspace, cycleAlreadyCompleted, cycleNotStarted,
    cycleCompletionScopeChanged, cycleCompletionDoneChanged, cycleCompletionCanceledChanged,
    cycleRolloverActive, nextCycleRolloverActive, wrongRolloverTeam, wrongRolloverCycle,
    closedRolloverCycle, cycleRolloverCountChanged, cycleRolloverCapacity]
  effects := [
    .create "rollover" "tracker_cycle_rollover" [("cycle", f "c.id"), ("next", f "n.id"),
      ("trigger", str "manual"), ("requested_revision", f "input.requested_revision"),
      ("moved", int 0), ("started_at", f "now")],
    .update "c" [("rollover", f "rollover.id")], .update "n" [("rollover", f "rollover.id")]]

def trackerAdvanceCycleRollover : Command where
  name := "tracker_advance_cycle_rollover"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "cycle" "tracker_cycle",
    refParam "assignment" "tracker_cycle_assignment", refParam "rollover" "tracker_cycle_rollover"]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "c" "tracker_cycle" "cycle",
    bindField "t" "tracker_team" "c" "team", bindInput "a" "tracker_cycle_assignment" "assignment",
    bindField "i" "tracker_item" "a" "item", bindInput "p" "tracker_cycle_rollover" "rollover",
    bindField "n" "tracker_cycle" "p" "next"]
  checks := [deletedCycleTeam, wrongCycleWorkspace, cycleAlreadyCompleted, cycleNotStarted,
    notAnActiveIssue, wrongCycleAssignment, wrongRolloverAssignmentTeam, wrongRolloverIssueTeam,
    wrongRolloverTeam, wrongRolloverCycle, closedRolloverCycle, fullRolloverCycle,
    finishedRolloverIssue, wrongRolloverRecord, wrongRolloverSourceLock, wrongRolloverTargetLock]
  effects := [.update "a" [("cycle", f "n.id"), ("cycle_id", f "n.id"), ("updated_at", f "now")],
    .update "p" [("moved", plus "p.moved" (int 1))]]

def trackerFinishCycleRollover : Command where
  name := "tracker_finish_cycle_rollover"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "cycle" "tracker_cycle",
    refParam "rollover" "tracker_cycle_rollover"]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "c" "tracker_cycle" "cycle",
    bindField "t" "tracker_team" "c" "team", bindInput "p" "tracker_cycle_rollover" "rollover",
    bindField "n" "tracker_cycle" "p" "next"]
  checks := [deletedCycleTeam, wrongCycleWorkspace, cycleAlreadyCompleted, cycleNotStarted,
    unfinishedCycleIssues, wrongRolloverRecord, wrongRolloverSourceLock, wrongRolloverTargetLock]
  effects := [
    .update "c" [("completed_at", f "now"), ("updated_at", f "now"), ("rollover", .lit .none)],
    .update "n" [("rollover", .lit .none)],
    .update "p" [("done", f "c.done_scope"), ("canceled", f "c.canceled_scope"),
      ("finished_at", f "now")]]

def trackerBeginEndedCycleRollover : Command where
  name := "tracker_begin_ended_cycle_rollover"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "cycle" "tracker_cycle", param "scope" .int,
    param "done" .int, param "canceled" .int, refParam "previous" "tracker_cycle" false,
    refParam "next" "tracker_cycle", param "requested_revision" .int, param "unfinished" .int]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "c" "tracker_cycle" "cycle",
    bindField "t" "tracker_team" "c" "team",
    bindInput "previous" "tracker_cycle" "previous" (optional := true),
    bindInput "n" "tracker_cycle" "next"]
  checks := [deletedCycleTeam, wrongCycleWorkspace, cycleAlreadyCompleted, cycleNotStarted,
    cycleCompletionScopeChanged, cycleCompletionDoneChanged, cycleCompletionCanceledChanged,
    cycleHasNotEnded, cyclePredecessorNotCompleted, cycleRolloverActive, nextCycleRolloverActive,
    wrongRolloverTeam, wrongRolloverCycle, closedRolloverCycle, cycleRolloverCountChanged,
    cycleRolloverCapacity]
  effects := [
    .create "rollover" "tracker_cycle_rollover" [("cycle", f "c.id"), ("next", f "n.id"),
      ("trigger", str "ended"), ("requested_revision", f "input.requested_revision"),
      ("moved", int 0), ("started_at", f "now")],
    .update "c" [("rollover", f "rollover.id")], .update "n" [("rollover", f "rollover.id")]]

def trackerBeginWorkflowArchive : Command where
  name := "tracker_begin_workflow_archive"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "team" "tracker_team",
    refParam "state" "tracker_state", refParam "replacement" "tracker_state",
    param "expected_revision" .int, param "request" .text,
    refParam "category_witness" "tracker_state"]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "t" "tracker_team" "team",
    bindInput "s" "tracker_state" "state", bindInput "p" "tracker_state" "replacement",
    bindInput "w" "tracker_state" "category_witness"]
  checks := [workflowWrongWorkspace, workflowTeamDeleted, workflowArchiveSourceTeam,
    workflowArchiveSourceActive, workflowArchiveSourceSystem, workflowReplacementInvalid,
    workflowReplacementTeam, workflowReplacementInactive, workflowReplacementSystem,
    workflowRevisionConflict, workflowArchiveInProgress, workflowRevisionExhausted,
    workflowLastInCategory, workflowRemainingStateTeam, workflowRemainingStateCategory,
    workflowRemainingStateActive, workflowRemainingStateOrdinary, workflowDefaultState]
  effects := [
    .create "archive" "tracker_workflow_archive_request" [("team", f "t.id"), ("state", f "s.id"),
      ("replacement", f "p.id"), ("request", f "input.request"),
      ("workflow_revision", f "t.workflow_revision"), ("completed", .lit (.bool false)),
      ("witness", f "w.id"), ("moved_count", int 0), ("processed_count", int 0)],
    .update "t" [("archive_pending", f "archive.id")],
    .update "s" [("archive_pending", f "archive.id")]]

def trackerAdvanceWorkflowArchive : Command where
  name := "tracker_advance_workflow_archive"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "team" "tracker_team",
    refParam "state" "tracker_state", refParam "replacement" "tracker_state",
    refParam "item" "tracker_item", refParam "archive" "tracker_workflow_archive_request"]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "t" "tracker_team" "team",
    bindInput "s" "tracker_state" "state", bindInput "p" "tracker_state" "replacement",
    bindInput "i" "tracker_item" "item", bindInput "a" "tracker_workflow_archive_request" "archive"]
  checks := [workflowWrongWorkspace, workflowTeamDeleted, workflowArchiveSourceTeam,
    workflowArchiveSourceActive, workflowArchiveSourceSystem, workflowReplacementInvalid,
    workflowReplacementTeam, workflowReplacementInactive, workflowReplacementSystem,
    workflowArchiveMovePlanTeam, workflowArchiveMovePlanState, workflowArchiveMovePlanReplacement,
    workflowArchiveMovePlanComplete, workflowArchiveWrongKind, workflowArchiveIssueWorkspace,
    workflowArchiveIssueTeam, workflowArchiveIssueChanged, workflowArchiveReservationChanged]
  effects := [
    .update "i" [("state", f "p.id"), ("status", f "p.status"),
      ("updated_at", .ite (f "i.deleted") (f "i.updated_at") (f "now"))],
    .update "a" [("processed_count", plus "a.processed_count" (int 1)),
      ("moved_count", .ite (f "i.deleted") (f "a.moved_count") (plus "a.moved_count" (int 1)))]]

def trackerFinishWorkflowArchive : Command where
  name := "tracker_finish_workflow_archive"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "team" "tracker_team",
    refParam "state" "tracker_state", refParam "replacement" "tracker_state",
    refParam "archive" "tracker_workflow_archive_request", param "expected_revision" .int]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "t" "tracker_team" "team",
    bindInput "s" "tracker_state" "state", bindInput "p" "tracker_state" "replacement",
    bindInput "a" "tracker_workflow_archive_request" "archive",
    bindField "w" "tracker_state" "a" "witness"]
  checks := [workflowWrongWorkspace, workflowTeamDeleted, workflowArchiveSourceTeam,
    workflowArchiveSourceActive, workflowArchiveSourceSystem, workflowReplacementInvalid,
    workflowReplacementTeam, workflowReplacementInactive, workflowReplacementSystem,
    workflowRevisionConflict, workflowRevisionExhausted, workflowArchivePlanComplete,
    workflowArchivePlanTeam, workflowArchivePlanSource, workflowArchivePlanReplacement,
    workflowArchivePlanChanged, workflowLastInCategory, workflowRemainingStateTeam,
    workflowRemainingStateCategory, workflowRemainingStateActive, workflowRemainingStateOrdinary,
    workflowArchiveNonempty, workflowDefaultState, workflowArchiveReservationChanged]
  effects := [
    .update "s" [("active", .lit (.bool false)), ("replaced_by", f "p.id"),
      ("archive_pending", .lit .none)],
    .update "t" [("workflow_revision", plus "t.workflow_revision" (int 1)),
      ("default_state", .ite archiveMatchesDefaultState (f "p.id") (f "t.default_state")),
      ("default_started_state", .ite
          (both archiveMatchesDefaultStartedState (eq (f "s.category") (f "p.category")))
          (f "p.id")
          (.ite archiveMatchesDefaultStartedState (.lit .none) (f "t.default_started_state"))),
      ("default_completed_state", .ite
          (both archiveMatchesDefaultCompletedState (eq (f "s.category") (f "p.category")))
          (f "p.id")
          (.ite archiveMatchesDefaultCompletedState (.lit .none) (f "t.default_completed_state"))),
      ("default_canceled_state", .ite
          (both archiveMatchesDefaultCanceledState (eq (f "s.category") (f "p.category")))
          (f "p.id")
          (.ite archiveMatchesDefaultCanceledState (.lit .none) (f "t.default_canceled_state"))),
      ("archive_pending", .lit .none)],
    .update "a" [("completed", .lit (.bool true))]]

def trackerCreateContextualIssueView : Command where
  name := "tracker_create_contextual_issue_view"
  roles := ["owner", "admin", "member"]
  params := [refParam "root" "tracker_root", param "request_hash" .str, param "name" .str,
    param "description" .text, param "display_order" .int, refParam "team" "tracker_team" false,
    param "team_context" .bool, param "expression" .text, refParam "context" "tracker_item",
    param "context_kind" .str]
  bindings := [bindInput "r" "tracker_root" "root",
    bindInput "t" "tracker_team" "team" (optional := true), bindInput "c" "tracker_item" "context"]
  checks := [sharedViewEmptyName, sharedViewContextMissing, sharedViewTeamWorkspace,
    sharedViewTeamDeleted, sharedViewOrderRange, sharedViewOrderLowerBound,
    sharedViewEmptyExpression, issueViewContextAllowed, issueViewContextKind,
    issueViewContextWorkspace, issueViewContextDeleted, issueViewOneContext]
  effects := [
    .create "v" "tracker_shared_view" [("root", f "r.id"), ("owner_id", f "actor"),
      ("revision", int 1), ("deleted", .lit (.bool false)), ("created_at", f "now"),
      ("updated_at", f "now"), ("name", f "input.name"), ("description", f "input.description"),
      ("display_order", f "input.display_order"), ("team", f "input.team"),
      ("team_context", f "input.team_context"), ("expression", f "input.expression"),
      ("context_kind", f "c.kind"), ("context", f "c.id")]]

def trackerUpdateContextualIssueView : Command where
  name := "tracker_update_contextual_issue_view"
  roles := ["owner", "admin", "member"]
  params := [refParam "root" "tracker_root", refParam "view" "tracker_shared_view",
    param "expected_revision" .int, param "request_hash" .str, param "name" .str,
    param "description" .text, param "display_order" .int, refParam "team" "tracker_team" false,
    param "team_context" .bool, param "expression" .text, refParam "context" "tracker_item",
    param "context_kind" .str]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "v" "tracker_shared_view" "view",
    bindInput "t" "tracker_team" "team" (optional := true), bindInput "c" "tracker_item" "context"]
  checks := [sharedViewWrongWorkspace, sharedViewWrongOwner, sharedViewDeleted,
    sharedViewRevisionConflict, sharedViewRevisionExhausted, sharedViewEmptyName,
    sharedViewContextMissing, sharedViewTeamWorkspace, sharedViewTeamDeleted, sharedViewOrderRange,
    sharedViewOrderLowerBound, sharedViewEmptyExpression, issueViewContextAllowed,
    issueViewContextKind, issueViewContextWorkspace, issueViewContextDeleted, issueViewOneContext,
    viewResultKindChanged]
  effects := [
    .update "v" [("updated_at", f "now"), ("revision", plus "v.revision" (int 1)),
      ("name", f "input.name"), ("description", f "input.description"),
      ("display_order", f "input.display_order"), ("team", f "input.team"),
      ("team_context", f "input.team_context"), ("status", .lit .none), ("priority", .lit .none),
      ("has_due_date", .lit .none), ("subissue", .lit .none), ("expression", f "input.expression"),
      ("context_kind", f "c.kind"), ("context", f "c.id")]]

def trackerClearIssueViewContext : Command where
  name := "tracker_clear_issue_view_context"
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
    sharedViewOrderLowerBound, sharedViewEmptyExpression,
    check "issue_view_has_no_planning_context"
      "Choose a view that is scoped to a project or initiative."
      (isSet (f "v.context")),
    viewResultKindChanged]
  effects := [
    .update "v" [("updated_at", f "now"), ("revision", plus "v.revision" (int 1)),
      ("name", f "input.name"), ("description", f "input.description"),
      ("display_order", f "input.display_order"), ("team", f "input.team"),
      ("team_context", f "input.team_context"), ("status", .lit .none), ("priority", .lit .none),
      ("has_due_date", .lit .none), ("subissue", .lit .none), ("expression", f "input.expression"),
      ("context_kind", .lit .none), ("context", .lit .none)]]

def commands : List Command := [
  trackerCreateIssueRelationWithNote, trackerRemoveIssueRelationWithNote,
  trackerRestoreIssueRelationWithNote, trackerRemoveBlockingRelationWithNote,
  trackerRecordEndedCycleCompletion, trackerBeginCycleRollover, trackerAdvanceCycleRollover,
  trackerFinishCycleRollover, trackerBeginEndedCycleRollover, trackerBeginWorkflowArchive,
  trackerAdvanceWorkflowArchive, trackerFinishWorkflowArchive, trackerCreateContextualIssueView,
  trackerUpdateContextualIssueView, trackerClearIssueViewContext]

/-! ## Views -/

def trackerCycleRolloverView : View where
  name := "tracker_cycle_rollover"
  root := "tracker_cycle"
  member := "tracker_cycle_rollover"
  relation := "cycle"
  reason := str "retained cycle rollover"

def trackerContextualIssueViewsView : View where
  name := "tracker_contextual_issue_views"
  root := "tracker_item"
  member := "tracker_shared_view"
  relation := "context"
  select := neg (f "member.deleted")
  reason := str "contextual issue view"
  sort := [{ field := "display_order" }, { field := "name" }]

def views : List View := [trackerCycleRolloverView, trackerContextualIssueViewsView]

/-! ## Conditions -/

def conditions : List Condition := [
  { id := "cycle_is_first"
    meaning := "This is the first numbered cycle."
    holds := .expr (eq (f "c.number") (int 1))
    examples := [{ env := [("c.number", .int 1)], holds := true },
        { env := [("c.number", .int 2)], holds := false }]
    question := "Is this the first cycle?" },
  { id := "cycle_previous_number_matches"
    meaning := "The predecessor has the preceding cycle number."
    holds := .expr cyclePreviousNumberMatches
    examples := [
        { env := [("c.number", .int 2), ("t.id", .str "team"), ("previous.team", .str "team"),
              ("previous.number", .int 1), ("previous.completed_at", .int 1)]
          holds := true },
        { env := [("c.number", .int 3), ("previous.number", .int 1)], holds := false }]
    question := "Is this the preceding cycle number?" },
  { id := "cycle_previous_is_closed"
    meaning := "The preceding cycle has completed."
    holds := .expr (isSet (f "previous.completed_at"))
    examples := [
        { env := [("c.number", .int 2), ("t.id", .str "team"), ("previous.team", .str "team"),
              ("previous.number", .int 1), ("previous.completed_at", .int 1)]
          holds := true },
        { env := [], holds := false }]
    question := "Has the preceding cycle completed?" },
  { id := "cycle_previous_team_matches"
    meaning := "The preceding cycle belongs to this team."
    holds := .expr (eq (f "previous.team") (f "t.id"))
    examples := [
        { env := [("c.number", .int 2), ("t.id", .str "team"), ("previous.team", .str "team"),
              ("previous.number", .int 1), ("previous.completed_at", .int 1)]
          holds := true },
        { env := [("t.id", .str "team"), ("previous.team", .str "other")], holds := false }]
    question := "Does the preceding cycle belong to this team?" },
  { id := "cycle_previous_is_ready"
    meaning := "The immediate predecessor on this team has completed."
    holds := .expr cyclePreviousIsReady
    examples := [
        { env := [("c.number", .int 2), ("t.id", .str "team"), ("previous.team", .str "team"),
              ("previous.number", .int 1), ("previous.completed_at", .int 1)]
          holds := true },
        { env := [("c.number", .int 2)], holds := false }]
    question := "Is the preceding cycle ready?" },
  { id := "ended_cycle_predecessor_ready"
    meaning := "The preceding numbered cycle on this team must have completed."
    holds := .expr endedCyclePredecessorReady
    examples := [{ env := [("c.number", .int 1)], holds := true },
        { env := [("c.number", .int 2), ("t.id", .str "team"), ("previous.team", .str "team"),
              ("previous.number", .int 1), ("previous.completed_at", .int 1)]
          holds := true },
        { env := [("c.number", .int 2), ("t.id", .str "team"), ("previous.team", .str "team"),
              ("previous.number", .int 1)]
          holds := false }]
    question := "Is this the first cycle or has its own predecessor finished?" },
  { id := "source_cycle_rollover_idle"
    meaning := "The source cycle has no active rollover."
    holds := .expr (neg (isSet (f "c.rollover")))
    examples := [{ env := [], holds := true },
        { env := [("c.rollover", .str "plan")], holds := false }]
    question := "Can this cycle start a rollover?" },
  { id := "target_cycle_rollover_idle"
    meaning := "The destination cycle has no active rollover."
    holds := .expr (neg (isSet (f "n.rollover")))
    examples := [{ env := [], holds := true },
        { env := [("n.rollover", .str "plan")], holds := false }]
    question := "Can this cycle receive a rollover?" },
  { id := "rollover_count_matches"
    meaning := "The plan counts the current unfinished issues."
    holds := .expr rolloverCountMatches
    examples := [
        { env := [("c.active_scope", .int 8), ("c.done_scope", .int 2),
              ("c.canceled_scope", .int 1), ("input.unfinished", .int 5)]
          holds := true },
        { env := [("c.active_scope", .int 8), ("c.done_scope", .int 2),
              ("c.canceled_scope", .int 1), ("input.unfinished", .int 4)]
          holds := false }]
    question := "Does the unfinished count still match?" },
  { id := "rollover_target_has_capacity"
    meaning := "All unfinished issues fit in the successor."
    holds := .expr rolloverTargetHasCapacity
    examples := [{ env := [("n.scope", .int 990), ("input.unfinished", .int 10)], holds := true },
        { env := [("n.scope", .int 990), ("input.unfinished", .int 11)], holds := false }]
    question := "Is there room for every unfinished issue?" },
  { id := "workflow_archive_keeps_reservation"
    meaning := "Both reservations belong to the current archive."
    holds := .expr workflowArchiveKeepsReservation
    examples := [
        { env := [("t.archive_pending", .str "archive"), ("s.archive_pending", .str "archive"),
              ("a.id", .str "archive")]
          holds := true },
        { env := [("t.archive_pending", .str "archive"), ("s.archive_pending", .str "other"),
              ("a.id", .str "archive")]
          holds := false }]
    question := "Does this request still own the reservations?" },
  { id := "workflow_archive_destination_available"
    meaning := "An issue can stay in its state or move to an available state."
    holds := .expr workflowArchiveDestinationAvailable
    examples := [
        { env := [("s.archive_pending", .str "archive"), ("s.id", .str "source"),
              ("i.state", .str "source")]
          holds := true },
        { env := [("s.archive_pending", .str "archive"), ("s.id", .str "source"),
              ("i.state", .str "other")]
          holds := false }]
    question := "Can this issue use the state?" },
  { id := "issue_view_allowed_context_kind"
    meaning := "The destination is a project or initiative."
    holds := .expr issueViewAllowedContextKind
    examples := [{ env := [("c.kind", .str "project")], holds := true },
        { env := [("c.kind", .str "issue")], holds := false }]
    question := "Can a view use this destination?" },
  { id := "issue_view_matches_context_kind"
    meaning := "The destination has the requested kind."
    holds := .expr (eq (f "c.kind") (f "input.context_kind"))
    examples := [
        { env := [("c.kind", .str "initiative"), ("input.context_kind", .str "initiative")]
          holds := true },
        { env := [("c.kind", .str "project"), ("input.context_kind", .str "initiative")]
          holds := false }]
    question := "Does the selected destination match the context kind?" },
  { id := "issue_view_context_is_in_workspace"
    meaning := "The destination belongs to the view's workspace."
    holds := .expr (eq (f "c.root") (f "r.id"))
    examples := [
        { env := [("c.root", .str "workspace"), ("r.id", .str "workspace")], holds := true },
        { env := [("c.root", .str "other"), ("r.id", .str "workspace")], holds := false }]
    question := "Can this workspace use the selected destination?" },
  { id := "issue_view_uses_one_context"
    meaning := "A project or initiative context excludes a team context."
    holds := .expr issueViewUsesOneContext
    examples := [{ env := [("input.team_context", .bool false)], holds := true },
        { env := [("input.team_context", .bool true), ("input.team", .str "team")], holds := false }]
    question := "Is the selected project or initiative the only context?" },
  { id := "issue_view_has_planning_context"
    meaning := "The view has a project or initiative destination."
    holds := .expr (isSet (f "v.context"))
    examples := [{ env := [("v.context", .str "project")], holds := true },
        { env := [], holds := false }]
    question := "Does this view have a planning destination?" }]

/-! ## Decisions -/

def decisions : List AppDecision := [
  { id := "tracker_create_issue_with_creator_description"
    question := "Which initial description should the issue store?"
    purpose := "Record the initial text chosen by the caller, including an empty description."
    command := "tracker_create_issue_with_creator"
    decides := .value "i" "description"
    outcomes := [
        { name := "Use the supplied description"
          when := .cond "description_supplied"
          value := some (f "input.description") }]
    otherwise := { name := "Start with an empty description", value := some (str "") } },
  { id := "tracker_create_team_issue_with_creator_description"
    question := "Which initial description should the issue store?"
    purpose := "Record the initial text chosen by the caller, including an empty description."
    command := "tracker_create_team_issue_with_creator"
    decides := .value "i" "description"
    outcomes := [
        { name := "Use the supplied description"
          when := .cond "description_supplied"
          value := some (f "input.description") }]
    otherwise := { name := "Start with an empty description", value := some (str "") } },
  { id := "tracker_create_child_issue_with_creator_description"
    question := "Which initial description should the issue store?"
    purpose := "Record the initial text chosen by the caller, including an empty description."
    command := "tracker_create_child_issue_with_creator"
    decides := .value "i" "description"
    outcomes := [
        { name := "Use the supplied description"
          when := .cond "description_supplied"
          value := some (f "input.description") }]
    otherwise := { name := "Start with an empty description", value := some (str "") } },
  { id := "tracker_create_team_child_issue_with_creator_description"
    question := "Which initial description should the issue store?"
    purpose := "Record the initial text chosen by the caller, including an empty description."
    command := "tracker_create_team_child_issue_with_creator"
    decides := .value "i" "description"
    outcomes := [
        { name := "Use the supplied description"
          when := .cond "description_supplied"
          value := some (f "input.description") }]
    otherwise := { name := "Start with an empty description", value := some (str "") } },
  { id := "archive_updates_initial_state_resumed"
    question := "Which state starts new issues after this archive?"
    purpose := "Use the replacement only when the default workflow state identifier equals the requested state to archive."
    command := "tracker_finish_workflow_archive"
    decides := .value "t" "default_state"
    outcomes := [
        { name := "Use the replacement"
          when := .cond "archive_matches_default_state"
          value := some (f "p.id") }]
    otherwise := { name := "Keep the initial state", value := some (f "t.default_state") } },
  { id := "resumed_workflow_archive_counts_visible_issue"
    question := "How many visible issues has this archive moved?"
    purpose := "Count visible moves while keeping the separate total that includes Trash."
    command := "tracker_advance_workflow_archive"
    decides := .value "a" "moved_count"
    outcomes := [
        { name := "Keep the count for an issue in Trash"
          when := .cond "archive_deleted_issue"
          value := some (f "a.moved_count") }]
    otherwise := { name := "Count the visible issue", value := some (plus "a.moved_count" (int 1)) } }]

/-! ## Labels and purposes -/

def notes : List Note := [
  label (.field "tracker_relation_change_note" "root") "Tracker workspace",
  label (.field "tracker_relation_change_note" "body") "Relation change note",
  label (.field "tracker_issue_relation" "change_note") "Most recent note reference",
  label (.field "tracker_relation_activity" "change_note") "Note for this change",
  { subject := .command "tracker_create_issue_relation_with_note"
    purpose := "Change the relation and retain its note on both affected issues." },
  label (.input "tracker_create_issue_relation_with_note" "set") "Workspace relation set",
  label (.input "tracker_create_issue_relation_with_note" "source") "Source issue",
  label (.input "tracker_create_issue_relation_with_note" "target") "Target issue",
  label (.input "tracker_create_issue_relation_with_note" "note") "Note for this change",
  { subject := .command "tracker_remove_issue_relation_with_note"
    purpose := "Change the relation and retain its note on both affected issues." },
  label (.input "tracker_remove_issue_relation_with_note" "set") "Workspace relation set",
  label (.input "tracker_remove_issue_relation_with_note" "relation") "Current relation",
  { subject := .input "tracker_remove_issue_relation_with_note" "expected_revision"
    label := "Current relation revision"
    unit := some "revisions" },
  label (.input "tracker_remove_issue_relation_with_note" "note") "Note for this change",
  { subject := .command "tracker_restore_issue_relation_with_note"
    purpose := "Change the relation and retain its note on both affected issues." },
  label (.input "tracker_restore_issue_relation_with_note" "set") "Workspace relation set",
  label (.input "tracker_restore_issue_relation_with_note" "relation") "Current relation",
  { subject := .input "tracker_restore_issue_relation_with_note" "expected_revision"
    label := "Current relation revision"
    unit := some "revisions" },
  label (.input "tracker_restore_issue_relation_with_note" "note") "Note for this change",
  { subject := .command "tracker_remove_blocking_relation_with_note"
    purpose := "Change the relation and retain its note on both affected issues." },
  label (.input "tracker_remove_blocking_relation_with_note" "set") "Workspace relation set",
  label (.input "tracker_remove_blocking_relation_with_note" "relation") "Current relation",
  { subject := .input "tracker_remove_blocking_relation_with_note" "expected_revision"
    label := "Current relation revision"
    unit := some "revisions" },
  label (.input "tracker_remove_blocking_relation_with_note" "note") "Note for this change",
  label (.field "tracker_cycle_completion" "trigger") "How the cycle finished",
  { subject := .command "tracker_record_ended_cycle_completion"
    purpose := "Record scope and carryover for an ended cycle after its predecessor has completed." },
  label (.input "tracker_record_ended_cycle_completion" "root") "Tracker workspace",
  label (.input "tracker_record_ended_cycle_completion" "cycle") "Ended cycle",
  label (.input "tracker_record_ended_cycle_completion" "plan") "Exact completion plan",
  label (.input "tracker_record_ended_cycle_completion" "scope") "Active assigned issues" "issues",
  label (.input "tracker_record_ended_cycle_completion" "done") "Completed assigned issues" "issues",
  { subject := .input "tracker_record_ended_cycle_completion" "canceled"
    label := "Canceled assigned issues"
    unit := some "issues" },
  label (.input "tracker_record_ended_cycle_completion" "previous") "Preceding numbered cycle",
  label (.field "tracker_cycle" "rollover") "Active rollover reservation",
  purpose (.view "tracker_cycle_rollover") "Read a cycle's retained rollover.",
  label (.field "tracker_cycle_rollover" "cycle") "Source cycle",
  label (.field "tracker_cycle_rollover" "next") "Successor cycle",
  label (.field "tracker_cycle_rollover" "trigger") "Completion cause",
  { subject := .field "tracker_cycle_rollover" "requested_revision"
    label := "Originally requested cycle revision"
    unit := some "revisions" },
  label (.field "tracker_cycle_rollover" "moved") "Issues carried over" "issues",
  label (.field "tracker_cycle_rollover" "done") "Completed issues at closing" "issues",
  label (.field "tracker_cycle_rollover" "canceled") "Canceled issues at closing" "issues",
  label (.field "tracker_cycle_rollover" "started_at") "Rollover start time",
  label (.field "tracker_cycle_rollover" "finished_at") "Rollover finish time",
  { subject := .command "tracker_begin_cycle_rollover"
    purpose := "Reserve the source and successor and record the start of a resumable rollover." },
  label (.input "tracker_begin_cycle_rollover" "root") "Tracker workspace",
  label (.input "tracker_begin_cycle_rollover" "cycle") "Source cycle",
  label (.input "tracker_begin_cycle_rollover" "scope") "Active assigned issues" "issues",
  label (.input "tracker_begin_cycle_rollover" "done") "Completed issues at closing" "issues",
  label (.input "tracker_begin_cycle_rollover" "canceled") "Canceled issues at closing" "issues",
  label (.input "tracker_begin_cycle_rollover" "next") "Successor cycle",
  { subject := .input "tracker_begin_cycle_rollover" "requested_revision"
    label := "Originally requested cycle revision"
    unit := some "revisions" },
  { subject := .input "tracker_begin_cycle_rollover" "unfinished"
    label := "Unfinished issues to carry over"
    unit := some "issues" },
  { subject := .command "tracker_advance_cycle_rollover"
    purpose := "Carry one unfinished issue over and advance the retained count in the same transaction." },
  label (.input "tracker_advance_cycle_rollover" "root") "Tracker workspace",
  label (.input "tracker_advance_cycle_rollover" "cycle") "Source cycle",
  label (.input "tracker_advance_cycle_rollover" "assignment") "Unfinished issue assignment",
  label (.input "tracker_advance_cycle_rollover" "rollover") "Current rollover record",
  { subject := .command "tracker_finish_cycle_rollover"
    purpose := "Close the source and release both reservations once no unfinished issues remain." },
  label (.input "tracker_finish_cycle_rollover" "root") "Tracker workspace",
  label (.input "tracker_finish_cycle_rollover" "cycle") "Source cycle",
  label (.input "tracker_finish_cycle_rollover" "rollover") "Current rollover record",
  { subject := .command "tracker_begin_ended_cycle_rollover"
    purpose := "Reserve the source and successor and record the start of a resumable rollover." },
  label (.input "tracker_begin_ended_cycle_rollover" "root") "Tracker workspace",
  label (.input "tracker_begin_ended_cycle_rollover" "cycle") "Source cycle",
  label (.input "tracker_begin_ended_cycle_rollover" "scope") "Active assigned issues" "issues",
  label (.input "tracker_begin_ended_cycle_rollover" "done") "Completed issues at closing" "issues",
  { subject := .input "tracker_begin_ended_cycle_rollover" "canceled"
    label := "Canceled issues at closing"
    unit := some "issues" },
  label (.input "tracker_begin_ended_cycle_rollover" "previous") "Preceding numbered cycle",
  label (.input "tracker_begin_ended_cycle_rollover" "next") "Successor cycle",
  { subject := .input "tracker_begin_ended_cycle_rollover" "requested_revision"
    label := "Originally requested cycle revision"
    unit := some "revisions" },
  { subject := .input "tracker_begin_ended_cycle_rollover" "unfinished"
    label := "Unfinished issues to carry over"
    unit := some "issues" },
  label (.field "tracker_team" "archive_pending") "Current workflow archive",
  label (.field "tracker_state" "archive_pending") "Archive for this source state",
  label (.field "tracker_workflow_archive_request" "witness") "Active state keeping the category",
  label (.field "tracker_workflow_archive_request" "processed_count") "Processed issues" "issues",
  { subject := .command "tracker_begin_workflow_archive"
    purpose := "Start a resumable workflow archive and reserve the team's configuration." },
  label (.input "tracker_begin_workflow_archive" "root") "Workspace",
  label (.input "tracker_begin_workflow_archive" "team") "Team",
  label (.input "tracker_begin_workflow_archive" "state") "State to archive",
  label (.input "tracker_begin_workflow_archive" "replacement") "Replacement state",
  { subject := .input "tracker_begin_workflow_archive" "expected_revision"
    label := "Current workflow revision"
    unit := some "revisions" },
  label (.input "tracker_begin_workflow_archive" "request") "Exact archive request",
  { subject := .input "tracker_begin_workflow_archive" "category_witness"
    label := "Other active state in this category" },
  { subject := .command "tracker_advance_workflow_archive"
    purpose := "Move one issue to the replacement and count its verified update." },
  label (.input "tracker_advance_workflow_archive" "root") "Workspace",
  label (.input "tracker_advance_workflow_archive" "team") "Team",
  label (.input "tracker_advance_workflow_archive" "state") "State to archive",
  label (.input "tracker_advance_workflow_archive" "replacement") "Replacement state",
  label (.input "tracker_advance_workflow_archive" "item") "Issue",
  label (.input "tracker_advance_workflow_archive" "archive") "Archive plan",
  { subject := .command "tracker_finish_workflow_archive"
    purpose := "Archive the empty state and update and release the team's workflow." },
  label (.input "tracker_finish_workflow_archive" "root") "Workspace",
  label (.input "tracker_finish_workflow_archive" "team") "Team",
  label (.input "tracker_finish_workflow_archive" "state") "State to archive",
  label (.input "tracker_finish_workflow_archive" "replacement") "Replacement state",
  label (.input "tracker_finish_workflow_archive" "archive") "Archive plan",
  { subject := .input "tracker_finish_workflow_archive" "expected_revision"
    label := "Current workflow revision"
    unit := some "revisions" },
  label (.field "tracker_shared_view" "context") "View destination",
  label (.field "tracker_shared_view" "context_kind") "View context kind",
  { subject := .view "tracker_contextual_issue_views"
    purpose := "Read the active issue views saved for a project or initiative in display order." },
  { subject := .command "tracker_create_contextual_issue_view"
    purpose := "Save a shared issue view with its checked project or initiative destination." },
  label (.input "tracker_create_contextual_issue_view" "root") "Tracker workspace",
  { subject := .input "tracker_create_contextual_issue_view" "request_hash"
    label := "Original view request fingerprint" },
  label (.input "tracker_create_contextual_issue_view" "name") "View name",
  label (.input "tracker_create_contextual_issue_view" "description") "View description",
  { subject := .input "tracker_create_contextual_issue_view" "display_order"
    label := "View display order"
    unit := some "positions" },
  label (.input "tracker_create_contextual_issue_view" "team") "Issue team",
  label (.input "tracker_create_contextual_issue_view" "team_context") "Use a team context",
  { subject := .input "tracker_create_contextual_issue_view" "expression"
    label := "Validated advanced issue filter" },
  { subject := .input "tracker_create_contextual_issue_view" "context"
    label := "Project or initiative view destination" },
  label (.input "tracker_create_contextual_issue_view" "context_kind") "Destination kind",
  { subject := .command "tracker_update_contextual_issue_view"
    purpose := "Save a shared issue view with its checked project or initiative destination." },
  label (.input "tracker_update_contextual_issue_view" "root") "Tracker workspace",
  label (.input "tracker_update_contextual_issue_view" "view") "Saved issue view",
  { subject := .input "tracker_update_contextual_issue_view" "expected_revision"
    label := "Last seen view revision"
    unit := some "revisions" },
  { subject := .input "tracker_update_contextual_issue_view" "request_hash"
    label := "Original view request fingerprint" },
  label (.input "tracker_update_contextual_issue_view" "name") "View name",
  label (.input "tracker_update_contextual_issue_view" "description") "View description",
  { subject := .input "tracker_update_contextual_issue_view" "display_order"
    label := "View display order"
    unit := some "positions" },
  label (.input "tracker_update_contextual_issue_view" "team") "Issue team",
  label (.input "tracker_update_contextual_issue_view" "team_context") "Use a team context",
  { subject := .input "tracker_update_contextual_issue_view" "expression"
    label := "Validated advanced issue filter" },
  { subject := .input "tracker_update_contextual_issue_view" "context"
    label := "Project or initiative view destination" },
  label (.input "tracker_update_contextual_issue_view" "context_kind") "Destination kind",
  { subject := .command "tracker_clear_issue_view_context"
    purpose := "Replace a contextual issue view with a workspace or team view." },
  label (.input "tracker_clear_issue_view_context" "root") "Tracker workspace",
  label (.input "tracker_clear_issue_view_context" "view") "Saved issue view",
  { subject := .input "tracker_clear_issue_view_context" "expected_revision"
    label := "Last seen view revision"
    unit := some "revisions" },
  { subject := .input "tracker_clear_issue_view_context" "request_hash"
    label := "Original view request fingerprint" },
  label (.input "tracker_clear_issue_view_context" "name") "View name",
  label (.input "tracker_clear_issue_view_context" "description") "View description",
  label (.input "tracker_clear_issue_view_context" "display_order") "View display order" "positions",
  label (.input "tracker_clear_issue_view_context" "team") "Issue team",
  label (.input "tracker_clear_issue_view_context" "team_context") "Use a team context",
  label (.input "tracker_clear_issue_view_context" "expression") "Validated advanced issue filter"]

/-! ## Quantities -/

def quantities : List Quantity := [
  { id := "rollover_terminal_issues"
    meaning := "Done and canceled issues still in the cycle."
    unit := some "issues"
    value := .expr (plus "c.done_scope" (f "c.canceled_scope"))
    examples := [
        { env := [("c.active_scope", .int 8), ("c.done_scope", .int 2),
              ("c.canceled_scope", .int 1)]
          value := .int 3 }] },
  { id := "rollover_unfinished_issues"
    meaning := "Active issues that still need carryover."
    unit := some "issues"
    value := .expr (.sub (f "c.active_scope") (plus "c.done_scope" (f "c.canceled_scope")))
    examples := [
        { env := [("c.active_scope", .int 8), ("c.done_scope", .int 2),
              ("c.canceled_scope", .int 1)]
          value := .int 5 }] }]

/-! ## Flows -/

def flows : List Flow := [
  { id := "save_initial_issue_description"
    name := "Save an initial issue description"
    sentence := "A tracker member can enter an initial description or leave it blank."
    main := false
    starts := .actor "tracker_member"
    ends := [.field "tracker_item" "description"]
    decisions := ["tracker_create_issue_with_creator_description",
        "tracker_create_team_issue_with_creator_description",
        "tracker_create_child_issue_with_creator_description",
        "tracker_create_team_child_issue_with_creator_description"] },
  { id := "resume_workflow_archive"
    name := "Resume a workflow archive"
    sentence := "Verify batch progress and keep a valid starting state after closing the archive."
    main := false
    starts := .actor "tracker_member"
    ends := [.field "tracker_workflow_archive_request" "moved_count",
        .field "tracker_team" "default_state"]
    decisions := ["archive_updates_initial_state_resumed",
        "resumed_workflow_archive_counts_visible_issue"] }]

end Rollover

end Curvier
