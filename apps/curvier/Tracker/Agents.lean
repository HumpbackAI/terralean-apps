import Tracker.Administration

/-!
# Work agents

Reordering workflow states, cycle replenishment and placement filters, then work agents:
an agent claims an issue under a lease, records evidence, updates and finishes its work and
leaves an activity trail. An expired lease ends the session on its own.
-/

open Memex Memex.KernelApp Memex.KernelAppStd Memex.DerivedTypes

namespace Curvier

/-! Expressions and checks that several commands share. -/

def reorderCategoryStateAvailable : Expr := both (f "category.active") (neg (f "category.system"))

def reorderPositionInRange : Expr :=
  both (lt (int 9) (f "input.position")) (lt (f "input.position") (int 1001))

def reorderPositionAligned : Expr := eq (.mod (f "input.position") (int 10)) (int 0)

def reorderPositionValid : Expr := both reorderPositionInRange reorderPositionAligned

def cycleReplenishWindowNotStarted : Expr := neg (lt (f "now") (f "input.window_start"))

def itemDeleted : Check :=
  check "item_deleted" "Choose an item that has not been deleted." (neg (f "i.deleted"))

def issueRequired : Check :=
  check "issue_required" "Choose an issue to claim." (fieldIs "i.kind" "issue")

def itemClosed : Check :=
  check "item_closed" "Reopen a Done or canceled issue before claiming it." unfinishedCycleIssue

def blockedBy : Check :=
  check "blocked_by" "Finish the issues blocking this item first."
    (eq (f "i.open_blocker_count") (int 0))

def agentLeaseRange : Expr :=
  both (atLeast (f "input.lease_seconds") 60) (neg (lt (int 86400) (f "input.lease_seconds")))

def leaseOutOfRange : Check :=
  check "lease_out_of_range" "A lease is 60 to 86400 seconds." agentLeaseRange

def agentUnstarted : Expr := either (fieldIs "i.status" "backlog") (fieldIs "i.status" "todo")

def agentStartNeedsState : Expr := both agentUnstarted (isSet (f "i.team"))

def agentStartStateMatches : Expr :=
  both (eq (f "s.team") (f "i.team")) (fieldIs "s.category" "started")

def agentStartStateAllowed : Expr :=
  .ite agentStartNeedsState (both agentStartStateMatches (both (f "s.active") (neg (f "s.system"))))
    (neg (isSet (f "input.state")))

def startedStateRequired : Check :=
  check "started_state_required" "For an unstarted team issue choose its active started state."
    agentStartStateAllowed

def agentDuplicateWorkflowTransition : Check :=
  check "duplicate_workflow_transition_required"
    "Resolve the duplicate and change its workflow in the same checked command."
    (neg (isSet (f "i.duplicate_canonical")))

def notCurrentClaim : Check :=
  check "not_current_claim" "Read the current agent_session on the issue."
    (eq (f "i.agent_session") (f "c.id"))

def agentHolder : Expr :=
  both (fieldIs "c.state" "active")
    (both (eq (f "c.holder") (f "actor")) (eq (f "c.worker") (f "input.worker")))

def notHolder : Check :=
  check "not_holder" "Only the worker holding this active claim or lock may do this." agentHolder

def leaseExpired : Check :=
  check "lease_expired" "Claim the issue again. This lease has expired."
    (lt (f "now") (f "c.lease_until"))

def missingEvidence : Check :=
  check "missing_evidence" "Enter new evidence of the result before completing the issue."
    (fieldIsNot "input.evidence" "")

def agentReady : Expr :=
  both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (neg agentMemberClosed)
      (both (eq (f "member.open_blocker_count") (int 0))
        (eq (f "member.active_agent_sessions") (int 0))))

namespace Agents

/-! ## Record types -/

def trackerAgentSession : RecordType where
  id := "tracker_agent_session"
  fields := [ref "item" "tracker_item", ref "root" "tracker_root", fld "holder" .uuid true,
    fld "worker" .str true, fld "model" .str true,
    choice "state" ["active", "released", "stale", "done"], fld "lease_seconds" .int true,
    fld "lease_until" .timestamp true, fld "claimed_at" .timestamp true, fld "ended_at" .timestamp,
    fld "end_reason" .str]
  queryable := ["root", "item", "holder", "worker", "state", "lease_until"]

def trackerAgentActivity : RecordType where
  id := "tracker_agent_activity"
  fields := [ref "root" "tracker_root", ref "item" "tracker_item", fld "actor_id" .uuid,
    fld "worker" .str true, fld "model" .str true, fld "action" .str true,
    fld "occurred_at" .timestamp true, fld "note" .markdown,
    ref "session" "tracker_agent_session" false]
  queryable := ["root", "item", "worker", "actor_id", "action", "occurred_at"]

def trackerAgentEvidence : RecordType where
  id := "tracker_agent_evidence"
  fields := [ref "item" "tracker_item", fld "entry" .str true, fld "pull_request" .str,
    fld "actor_id" .uuid true, fld "worker" .str true, fld "model" .str true,
    fld "recorded_at" .timestamp true]
  uniques := [["item", "entry"]]

def types : List RecordType := [trackerAgentSession, trackerAgentActivity, trackerAgentEvidence]

/-! ## Counts -/

def rollups : List RelationRollup := [
  { id := "tracker_item_active_agent_sessions"
    targetType := "tracker_item"
    generation := 1
    outputField := "active_agent_sessions"
    sourceType := "tracker_agent_session"
    sourceGeneration := 1
    relationField := "item"
    operation := .count
    filter := some (fieldIs "state" "active")
    cap := some { limit := 1
                  code := "already_claimed"
                  reason := "Read the issue's agent session for the holder and lease end." } }]

/-! ## Commands -/

def trackerSetWorkflowStatePosition : Command where
  name := "tracker_set_workflow_state_position"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "team" "tracker_team",
    param "expected_revision" .int, refParam "state" "tracker_state",
    refParam "category_state" "tracker_state", param "position" .int]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "t" "tracker_team" "team",
    bindInput "s" "tracker_state" "state", bindInput "category" "tracker_state" "category_state"]
  checks := [workflowWrongWorkspace, workflowTeamDeleted, workflowRevisionConflict,
    workflowRevisionExhausted, workflowStateWrongTeam, unavailableState,
    check "workflow_category_state_wrong_team" "Choose a category state in this team's workflow."
      (eq (f "category.team") (f "t.id")),
    check "workflow_category_state_unavailable"
      "Choose an active category state that is not a system state."
      reorderCategoryStateAvailable,
    check "workflow_reorder_wrong_category" "Reorder states within one category."
      (eq (f "s.category") (f "category.category")),
    check "workflow_reorder_bad_position" "Use a workflow position from 10 to 1000 in steps of 10."
      reorderPositionValid,
    workflowArchiveInProgress]
  effects := [.update "s" [("position", f "input.position")],
    .update "t" [("workflow_revision", plus "t.workflow_revision" (int 1))]]

def trackerCheckCycleReplenishmentWindow : Command where
  name := "tracker_check_cycle_replenishment_window"
  roles := ["owner"]
  params := [param "window_start" .timestamp, param "window_end" .timestamp]
  checks := [
    check "cycle_replenish_window_not_started" "Recalculate cycles using the current clock."
      cycleReplenishWindowNotStarted,
    check "cycle_replenish_window_expired" "Recalculate cycles using the current clock."
      (lt (f "now") (f "input.window_end"))]
  effects := []

def agentClaimItem : Command where
  name := "agent_claim_item"
  params := [refParam "item" "tracker_item", param "worker" .str, param "model" .str,
    param "lease_seconds" .int, refParam "state" "tracker_state" false]
  bindings := [bindInput "i" "tracker_item" "item",
    bindInput "s" "tracker_state" "state" (optional := true)]
  checks := [itemDeleted, issueRequired, itemClosed, blockedBy, leaseOutOfRange,
    startedStateRequired,
    check "already_claimed" "Read agent_session on the issue for the holder and lease end."
      (eq (f "i.active_agent_sessions") (int 0)),
    workflowStateArchiving, agentDuplicateWorkflowTransition]
  effects := [
    .create "n" "tracker_agent_session" [("item", f "i.id"), ("root", f "i.root"),
      ("holder", f "actor"), ("worker", f "input.worker"), ("model", f "input.model"),
      ("state", str "active"), ("lease_seconds", f "input.lease_seconds"),
      ("lease_until", plus "now" (.mul (f "input.lease_seconds") (int 1000000))),
      ("claimed_at", f "now")],
    .update "i" [("agent_session", f "n.id"), ("agent_worker", f "input.worker"),
      ("status", .ite agentUnstarted (str "in_progress") (f "i.status")),
      ("state", .ite (isSet (f "input.state")) (f "s.id") (f "i.state")), ("updated_at", f "now")],
    .create "a" "tracker_agent_activity" [("root", f "i.root"), ("item", f "i.id"),
      ("actor_id", f "actor"), ("worker", f "input.worker"), ("model", f "input.model"),
      ("action", str "claimed"), ("occurred_at", f "now"), ("session", f "n.id"),
      ("note", .lit .none)]]

def agentReclaimItem : Command where
  name := "agent_reclaim_item"
  params := [refParam "session" "tracker_agent_session", param "worker" .str, param "model" .str,
    param "lease_seconds" .int, refParam "state" "tracker_state" false]
  bindings := [bindInput "c" "tracker_agent_session" "session",
    bindField "i" "tracker_item" "c" "item",
    bindInput "s" "tracker_state" "state" (optional := true)]
  checks := [itemDeleted, issueRequired, itemClosed, blockedBy, leaseOutOfRange,
    startedStateRequired, notCurrentClaim,
    check "lease_live" "Wait until the lease end before reclaiming the issue."
      (neg (lt (f "now") (f "c.lease_until"))),
    check "claim_not_active" "Use agent_claim_item for a closed session."
      (fieldIs "c.state" "active"),
    workflowStateArchiving, agentDuplicateWorkflowTransition]
  effects := [
    .update "c" [("state", str "stale"), ("ended_at", f "now"), ("end_reason", str "expired")],
    .create "n" "tracker_agent_session" [("item", f "i.id"), ("root", f "i.root"),
      ("holder", f "actor"), ("worker", f "input.worker"), ("model", f "input.model"),
      ("state", str "active"), ("lease_seconds", f "input.lease_seconds"),
      ("lease_until", plus "now" (.mul (f "input.lease_seconds") (int 1000000))),
      ("claimed_at", f "now")],
    .update "i" [("agent_session", f "n.id"), ("agent_worker", f "input.worker"),
      ("status", .ite agentUnstarted (str "in_progress") (f "i.status")),
      ("state", .ite (isSet (f "input.state")) (f "s.id") (f "i.state")), ("updated_at", f "now")],
    .create "a" "tracker_agent_activity" [("root", f "i.root"), ("item", f "i.id"),
      ("actor_id", f "actor"), ("worker", f "input.worker"), ("model", f "input.model"),
      ("action", str "claimed"), ("occurred_at", f "now"), ("session", f "n.id"),
      ("note", .lit .none)]]

def agentRenewClaim : Command where
  name := "agent_renew_claim"
  params := [refParam "session" "tracker_agent_session", param "worker" .str, param "model" .str]
  bindings := [bindInput "c" "tracker_agent_session" "session",
    bindField "i" "tracker_item" "c" "item"]
  checks := [notCurrentClaim, notHolder, leaseExpired]
  effects := [.update "c" [("lease_until", plus "now" (.mul (f "c.lease_seconds") (int 1000000)))],
    .create "a" "tracker_agent_activity" [("root", f "i.root"), ("item", f "i.id"),
      ("actor_id", f "actor"), ("worker", f "input.worker"), ("model", f "input.model"),
      ("action", str "renewed"), ("occurred_at", f "now"), ("session", f "c.id"),
      ("note", .lit .none)]]

def agentEndClaim : Command where
  name := "agent_end_claim"
  params := [refParam "session" "tracker_agent_session", param "worker" .str, param "model" .str,
    param "note" .markdown false]
  bindings := [bindInput "c" "tracker_agent_session" "session",
    bindField "i" "tracker_item" "c" "item"]
  checks := [notCurrentClaim, notHolder, leaseExpired]
  effects := [
    .update "c" [("state", str "released"), ("ended_at", f "now"), ("end_reason", str "released")],
    .create "a" "tracker_agent_activity" [("root", f "i.root"), ("item", f "i.id"),
      ("actor_id", f "actor"), ("worker", f "input.worker"), ("model", f "input.model"),
      ("action", str "ended"), ("occurred_at", f "now"), ("session", f "c.id"),
      ("note", f "input.note")]]

def agentRecordEvidence : Command where
  name := "agent_record_evidence"
  params := [refParam "session" "tracker_agent_session", param "worker" .str, param "model" .str,
    param "evidence" .str, param "pull_request" .str false]
  bindings := [bindInput "c" "tracker_agent_session" "session",
    bindField "i" "tracker_item" "c" "item"]
  checks := [itemDeleted, notCurrentClaim, notHolder, leaseExpired, missingEvidence]
  effects := [
    .create "e" "tracker_agent_evidence" [("item", f "i.id"), ("entry", f "input.evidence"),
      ("pull_request", f "input.pull_request"), ("actor_id", f "actor"),
      ("worker", f "input.worker"), ("model", f "input.model"), ("recorded_at", f "now")],
    .update "c" [("lease_until", plus "now" (.mul (f "c.lease_seconds") (int 1000000)))],
    .create "a" "tracker_agent_activity" [("root", f "i.root"), ("item", f "i.id"),
      ("actor_id", f "actor"), ("worker", f "input.worker"), ("model", f "input.model"),
      ("action", str "evidence"), ("occurred_at", f "now"), ("session", f "c.id"),
      ("note", .lit .none)]]

def agentFinishItem : Command where
  name := "agent_finish_item"
  params := [refParam "session" "tracker_agent_session", param "worker" .str, param "model" .str,
    param "evidence" .str, param "pull_request" .str false]
  bindings := [bindInput "c" "tracker_agent_session" "session",
    bindField "i" "tracker_item" "c" "item"]
  checks := [itemDeleted, itemClosed, notCurrentClaim, notHolder, leaseExpired, missingEvidence,
    blockedBy,
    check "team_state_required" "Use agent_finish_team_item to choose the team's Done state."
      (neg (isSet (f "i.team"))),
    agentDuplicateWorkflowTransition]
  effects := [
    .create "e" "tracker_agent_evidence" [("item", f "i.id"), ("entry", f "input.evidence"),
      ("pull_request", f "input.pull_request"), ("actor_id", f "actor"),
      ("worker", f "input.worker"), ("model", f "input.model"), ("recorded_at", f "now")],
    .update "c" [("state", str "done"), ("ended_at", f "now"), ("end_reason", str "finished")],
    .update "i" [("status", str "done"), ("updated_at", f "now")],
    .create "a" "tracker_agent_activity" [("root", f "i.root"), ("item", f "i.id"),
      ("actor_id", f "actor"), ("worker", f "input.worker"), ("model", f "input.model"),
      ("action", str "done"), ("occurred_at", f "now"), ("session", f "c.id"), ("note", .lit .none)]]

def agentFinishTeamItem : Command where
  name := "agent_finish_team_item"
  params := [refParam "session" "tracker_agent_session", param "worker" .str, param "model" .str,
    param "evidence" .str, param "pull_request" .str false, refParam "state" "tracker_state"]
  bindings := [bindInput "c" "tracker_agent_session" "session",
    bindField "i" "tracker_item" "c" "item", bindInput "s" "tracker_state" "state"]
  checks := [itemDeleted, itemClosed, notCurrentClaim, notHolder, leaseExpired, missingEvidence,
    blockedBy,
    check "wrong_team" "Choose a Done state from this issue's team." (eq (f "s.team") (f "i.team")),
    check "not_done_state" "Choose a workflow state in the completed category."
      (fieldIs "s.category" "completed"),
    unavailableState, workflowStateArchiving, agentDuplicateWorkflowTransition]
  effects := [
    .create "e" "tracker_agent_evidence" [("item", f "i.id"), ("entry", f "input.evidence"),
      ("pull_request", f "input.pull_request"), ("actor_id", f "actor"),
      ("worker", f "input.worker"), ("model", f "input.model"), ("recorded_at", f "now")],
    .update "c" [("state", str "done"), ("ended_at", f "now"), ("end_reason", str "finished")],
    .update "i" [("status", str "done"), ("updated_at", f "now"), ("state", f "s.id")],
    .create "a" "tracker_agent_activity" [("root", f "i.root"), ("item", f "i.id"),
      ("actor_id", f "actor"), ("worker", f "input.worker"), ("model", f "input.model"),
      ("action", str "done"), ("occurred_at", f "now"), ("session", f "c.id"), ("note", .lit .none)]]

def agentUpdateItem : Command where
  name := "agent_update_item"
  params := [refParam "session" "tracker_agent_session", param "worker" .str, param "model" .str,
    param "title" .str false, param "description" .markdown false, param "priority" .int false,
    param "metadata" .text false]
  bindings := [bindInput "c" "tracker_agent_session" "session",
    bindField "i" "tracker_item" "c" "item"]
  checks := [itemDeleted, notCurrentClaim, notHolder, leaseExpired, emptyTitle, invalidPriority]
  effects := [
    .update "i" [("title", .ite (isSet (f "input.title")) (f "input.title") (f "i.title")),
      ("description", .ite (isSet (f "input.description")) (f "input.description")
          (f "i.description")),
      ("priority", .ite (isSet (f "input.priority")) (f "input.priority") (f "i.priority")),
      ("agent_metadata", .ite (isSet (f "input.metadata")) (f "input.metadata")
          (f "i.agent_metadata")),
      ("updated_at", f "now")],
    .update "c" [("lease_until", plus "now" (.mul (f "c.lease_seconds") (int 1000000)))],
    .create "a" "tracker_agent_activity" [("root", f "i.root"), ("item", f "i.id"),
      ("actor_id", f "actor"), ("worker", f "input.worker"), ("model", f "input.model"),
      ("action", str "updated"), ("occurred_at", f "now"), ("session", f "c.id"),
      ("note", .lit .none)]]

def agentCreateItem : Command where
  name := "agent_create_item"
  params := [refParam "root" "tracker_root", param "worker" .str, param "model" .str,
    param "title" .str, param "description" .markdown, param "priority" .int,
    param "metadata" .text]
  bindings := [bindInput "r" "tracker_root" "root"]
  checks := [emptyTitle, invalidPriority, initialDescriptionSupplied]
  effects := [.update "r" [("next_position", plus "r.next_position" (int 1))],
    .create "i" "tracker_item" [("title", f "input.title"), ("description", f "input.description"),
      ("priority", f "input.priority"), ("root", f "r.id"), ("kind", str "issue"),
      ("status", str "backlog"), ("metadata", str emptyObject),
      ("agent_metadata", f "input.metadata"), ("position", f "r.next_position"),
      ("legacy_revision", int 1), ("deleted", .lit (.bool false)), ("created_at", f "now"),
      ("updated_at", f "now")],
    .create "a" "tracker_agent_activity" [("root", f "i.root"), ("item", f "i.id"),
      ("actor_id", f "actor"), ("worker", f "input.worker"), ("model", f "input.model"),
      ("action", str "created"), ("occurred_at", f "now"), ("session", .lit .none),
      ("note", .lit .none)]]

def agentCommentItem : Command where
  name := "agent_comment_item"
  params := [refParam "item" "tracker_item", param "body" .markdown,
    refParam "parent" "tracker_comment" false, param "worker" .str, param "model" .str]
  bindings := [bindInput "i" "tracker_item" "item",
    bindInput "p" "tracker_comment" "parent" (optional := true)]
  checks := [deletedCommentItem, emptyComment, differentReplyItem, nestedReply,
    deletedParentComment]
  effects := [
    .create "c" "tracker_comment" [("item", f "i.id"), ("body", f "input.body"),
      ("parent_id", f "p.id"), ("author_id", f "actor"), ("position", f "now"),
      ("legacy_revision", int 1), ("created_at", f "now"), ("updated_at", f "now"),
      ("deleted", .lit (.bool false))],
    .create "a" "tracker_agent_activity" [("root", f "i.root"), ("item", f "i.id"),
      ("actor_id", f "actor"), ("worker", f "input.worker"), ("model", f "input.model"),
      ("action", str "commented"), ("occurred_at", f "now"), ("session", .lit .none),
      ("note", f "input.body")]]

def commands : List Command := [
  trackerSetWorkflowStatePosition, trackerCheckCycleReplenishmentWindow, agentClaimItem,
  agentReclaimItem, agentRenewClaim, agentEndClaim, agentRecordEvidence, agentFinishItem,
  agentFinishTeamItem, agentUpdateItem, agentCreateItem, agentCommentItem]

/-! ## Views -/

def trackerTeamLatestCyclesView : View where
  name := "tracker_team_latest_cycles"
  root := "tracker_team"
  member := "tracker_cycle"
  relation := "team"
  reason := str "most recent numbered cycles"
  sort := [{ field := "number", descending := true }]

def trackerIssuePlacementNodesView : View where
  name := "tracker_issue_placement_nodes"
  root := "tracker_item"
  member := "tracker_issue_node"
  relation := "item"
  reason := str "issue placement node"

def agentReadyItemsView : View where
  name := "agent_ready_items"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := agentReady
  reason := str "open and unclaimed issue with no unfinished blockers"
  sort := [{ field := "updated_at", descending := true }]

def agentRecentItemsView : View where
  name := "agent_recent_items"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (neg (f "member.deleted")) (fieldIs "member.kind" "issue")
  reason := str "recent issue"
  sort := [{ field := "updated_at", descending := true }]

def agentCreatedItemsView : View where
  name := "agent_created_items"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (neg (f "member.deleted")) (fieldIs "member.kind" "issue")
  reason := str "new issue"
  sort := [{ field := "created_at", descending := true }]

def agentLiveSessionsView : View where
  name := "agent_live_sessions"
  root := "tracker_root"
  member := "tracker_agent_session"
  relation := "root"
  select := fieldIs "member.state" "active"
  reason := str "active work session"
  sort := [{ field := "lease_until" }]

def agentActivityView : View where
  name := "agent_activity"
  root := "tracker_root"
  member := "tracker_agent_activity"
  relation := "root"
  reason := str "recent agent activity"
  sort := [{ field := "occurred_at", descending := true }]

def agentItemActivityView : View where
  name := "agent_item_activity"
  root := "tracker_item"
  member := "tracker_agent_activity"
  relation := "item"
  reason := str "agent activity on this item"
  sort := [{ field := "occurred_at", descending := true }]

def agentItemEvidenceView : View where
  name := "agent_item_evidence"
  root := "tracker_item"
  member := "tracker_agent_evidence"
  relation := "item"
  reason := str "evidence on this item"
  sort := [{ field := "recorded_at", descending := true }]

def views : List View := [
  trackerTeamLatestCyclesView, trackerIssuePlacementNodesView, agentReadyItemsView,
  agentRecentItemsView, agentCreatedItemsView, agentLiveSessionsView, agentActivityView,
  agentItemActivityView, agentItemEvidenceView]

/-! ## Timed actions -/

def timeTriggers : List TimeTrigger := [
  { id := "tracker_agent_lease"
    typeID := "tracker_agent_session"
    due := f "lease_until"
    condition := fieldIs "state" "active"
    actions := [
        { id := "stale"
          kind := .update
          typeID := "tracker_agent_session"
          fields := [{ fieldID := "state", expression := str "stale" },
              { fieldID := "ended_at", expression := f "__time_now" },
              { fieldID := "end_reason", expression := str "expired" }] },
        { id := "activity"
          kind := .create
          typeID := "tracker_agent_activity"
          fields := [{ fieldID := "root", expression := f "root" },
              { fieldID := "item", expression := f "item" },
              { fieldID := "worker", expression := f "worker" },
              { fieldID := "model", expression := f "model" },
              { fieldID := "action", expression := str "expired" },
              { fieldID := "occurred_at", expression := f "__time_now" },
              { fieldID := "session", expression := f "__time_record" }] }]
    catchupUs := 604800000000 }]

/-! ## Conditions -/

def conditions : List Condition := [
  { id := "reorder_category_state_available"
    meaning := "The category anchor is active and ordinary."
    holds := .expr reorderCategoryStateAvailable
    examples := [
        { env := [("category.active", .bool true), ("category.system", .bool false)]
          holds := true },
        { env := [("category.active", .bool true), ("category.system", .bool true)]
          holds := false },
        { env := [("category.active", .bool false), ("category.system", .bool false)]
          holds := false }]
    question := "Can this state identify the category to reorder?" },
  { id := "reorder_position_in_range"
    meaning := "The position fits within the workflow catalog."
    holds := .expr reorderPositionInRange
    examples := [{ env := [("input.position", .int 10)], holds := true },
        { env := [("input.position", .int 1000)], holds := true },
        { env := [("input.position", .int 0)], holds := false },
        { env := [("input.position", .int 1010)], holds := false }]
    question := "Does the position fit within the workflow catalog?" },
  { id := "reorder_position_aligned"
    meaning := "The position uses the category's regular spacing."
    holds := .expr reorderPositionAligned
    examples := [{ env := [("input.position", .int 20)], holds := true },
        { env := [("input.position", .int 21)], holds := false }]
    question := "Does the position use the category's regular spacing?" },
  { id := "reorder_position_valid"
    meaning := "The position fits the catalog and uses the category's regular spacing."
    holds := .expr reorderPositionValid
    examples := [{ env := [("input.position", .int 10)], holds := true },
        { env := [("input.position", .int 11)], holds := false },
        { env := [("input.position", .int 1010)], holds := false }]
    question := "Is the position valid for the category?" },
  { id := "cycle_replenish_window_not_started"
    meaning := "The clock has reached the planning window."
    holds := .expr cycleReplenishWindowNotStarted
    examples := [{ env := [("now", .int 2), ("input.window_start", .int 2)], holds := true },
        { env := [("now", .int 1), ("input.window_start", .int 2)], holds := false }] },
  { id := "cycle_replenish_window_expired"
    meaning := "The planning window is still current."
    holds := .expr (lt (f "now") (f "input.window_end"))
    examples := [{ env := [("now", .int 1), ("input.window_end", .int 2)], holds := true },
        { env := [("now", .int 2), ("input.window_end", .int 2)], holds := false }] },
  { id := "agent_open"
    meaning := "The item is open."
    holds := .expr unfinishedCycleIssue
    examples := [{ env := [("i.status", .str "todo")], holds := true },
        { env := [("i.status", .str "done")], holds := false }] },
  { id := "agent_lease_range"
    meaning := "The lease is within the supported range."
    holds := .expr agentLeaseRange
    examples := [{ env := [("input.lease_seconds", .int 60)], holds := true },
        { env := [("input.lease_seconds", .int 59)], holds := false }] },
  { id := "agent_holder"
    meaning := "The actor and worker hold this active session."
    holds := .expr agentHolder
    examples := [
        { env := [("c.state", .str "active"), ("c.holder", .str "key"), ("actor", .str "key"),
              ("c.worker", .str "worker"), ("input.worker", .str "worker")]
          holds := true },
        { env := [], holds := false }] },
  { id := "agent_unstarted"
    meaning := "The issue is in the unstarted queue."
    holds := .expr agentUnstarted
    examples := [{ env := [("i.status", .str "backlog")], holds := true },
        { env := [("i.status", .str "in_progress")], holds := false }]
    question := "Is the issue in the unstarted queue?" },
  { id := "agent_start_needs_state"
    meaning := "An unstarted team issue needs a workflow state."
    holds := .expr agentStartNeedsState
    examples := [{ env := [("i.status", .str "backlog"), ("i.team", .str "team")], holds := true },
        { env := [], holds := false }] },
  { id := "agent_start_state_matches"
    meaning := "The chosen state starts an issue on this team."
    holds := .expr agentStartStateMatches
    examples := [
        { env := [("i.team", .str "team"), ("s.team", .str "team"), ("s.category", .str "started")]
          holds := true },
        { env := [("i.team", .str "team"), ("s.team", .str "other"), ("s.category", .str "started")]
          holds := false }] },
  { id := "agent_start_state_allowed"
    meaning := "The supplied state matches the issue's workflow."
    holds := .expr agentStartStateAllowed
    examples := [{ env := [], holds := true },
        { env := [("i.status", .str "todo"), ("i.team", .str "team")], holds := false }] },
  { id := "agent_member_closed"
    meaning := "The item is closed."
    holds := .expr agentMemberClosed
    examples := [{ env := [("member.status", .str "done")], holds := true },
        { env := [("member.status", .str "todo")], holds := false }] },
  { id := "metadata_supplied"
    meaning := "The agent supplied metadata."
    holds := .expr (isSet (f "input.metadata"))
    examples := [{ env := [("input.metadata", .str "progress")], holds := true },
        { env := [], holds := false }]
    question := "Did the agent supply metadata?" },
  { id := "agent_ready"
    meaning := "Open issues without unfinished dependencies or active claims are ready."
    holds := .expr agentReady
    examples := [
        { env := [("member.kind", .str "issue"), ("member.status", .str "todo"),
              ("member.open_blocker_count", .int 0), ("member.active_agent_sessions", .int 0)]
          holds := true },
        { env := [("member.kind", .str "issue"), ("member.status", .str "todo"),
              ("member.open_blocker_count", .int 1), ("member.active_agent_sessions", .int 0)]
          holds := false }] }]

/-! ## Decisions -/

def decisions : List AppDecision := [
  { id := "agent_claim_item_status"
    question := "How does claiming the issue change its status?"
    purpose := "Move unstarted issues into work and leave other open states alone."
    command := "agent_claim_item"
    decides := .value "i" "status"
    outcomes := [
        { name := "Start work", when := .cond "agent_unstarted", value := some (str "in_progress") }]
    otherwise := { name := "Keep the current status", value := some (f "i.status") } },
  { id := "agent_claim_item_state"
    question := "Which started state should the issue store?"
    purpose := "Allow the caller to set the issue started state when supplied."
    command := "agent_claim_item"
    decides := .value "i" "state"
    outcomes := [
        { name := "Use supplied started state"
          when := .cond "state_supplied"
          value := some (f "s.id") }]
    otherwise := { name := "Keep the current state", value := some (f "i.state") } },
  { id := "agent_reclaim_item_status"
    question := "How does claiming the issue change its status?"
    purpose := "Move unstarted issues into work and leave other open states alone."
    command := "agent_reclaim_item"
    decides := .value "i" "status"
    outcomes := [
        { name := "Start work", when := .cond "agent_unstarted", value := some (str "in_progress") }]
    otherwise := { name := "Keep the current status", value := some (f "i.status") } },
  { id := "agent_reclaim_item_state"
    question := "Which started state should the issue store?"
    purpose := "Allow the caller to set the issue started state when supplied."
    command := "agent_reclaim_item"
    decides := .value "i" "state"
    outcomes := [
        { name := "Use supplied started state"
          when := .cond "state_supplied"
          value := some (f "s.id") }]
    otherwise := { name := "Keep the current state", value := some (f "i.state") } },
  { id := "agent_update_item_title"
    question := "Which title should the issue store?"
    purpose := "Allow the caller to set the issue title when supplied."
    command := "agent_update_item"
    decides := .value "i" "title"
    outcomes := [
        { name := "Use supplied title"
          when := .cond "title_supplied"
          value := some (f "input.title") }]
    otherwise := { name := "Keep the current title", value := some (f "i.title") } },
  { id := "agent_update_item_description"
    question := "Which description should the issue store?"
    purpose := "Allow the caller to set the issue description when supplied."
    command := "agent_update_item"
    decides := .value "i" "description"
    outcomes := [
        { name := "Use supplied description"
          when := .cond "description_supplied"
          value := some (f "input.description") }]
    otherwise := { name := "Keep the current description", value := some (f "i.description") } },
  { id := "agent_update_item_priority"
    question := "Which priority should the issue store?"
    purpose := "Allow the caller to set the issue priority when supplied."
    command := "agent_update_item"
    decides := .value "i" "priority"
    outcomes := [
        { name := "Use supplied priority"
          when := .cond "priority_supplied"
          value := some (f "input.priority") }]
    otherwise := { name := "Keep the current priority", value := some (f "i.priority") } },
  { id := "agent_update_item_agent_metadata"
    question := "Which agent metadata should the issue store?"
    purpose := "Allow the caller to set the issue agent metadata when supplied."
    command := "agent_update_item"
    decides := .value "i" "agent_metadata"
    outcomes := [
        { name := "Use supplied agent metadata"
          when := .cond "metadata_supplied"
          value := some (f "input.metadata") }]
    otherwise := { name := "Keep the current agent metadata", value := some (f "i.agent_metadata") } }]

/-! ## Labels and purposes -/

def notes : List Note := [
  { subject := .command "tracker_set_workflow_state_position"
    purpose := "Place an active ordinary state in its category and advance the team workflow revision." },
  label (.input "tracker_set_workflow_state_position" "root") "Tracker workspace",
  label (.input "tracker_set_workflow_state_position" "team") "Workflow team",
  { subject := .input "tracker_set_workflow_state_position" "expected_revision"
    label := "Last seen workflow revision"
    unit := some "revisions" },
  label (.input "tracker_set_workflow_state_position" "state") "State to position",
  { subject := .input "tracker_set_workflow_state_position" "category_state"
    label := "Active state identifying the category" },
  { subject := .input "tracker_set_workflow_state_position" "position"
    label := "Position within the category"
    unit := some "positions" },
  { subject := .view "tracker_team_latest_cycles"
    purpose := "Read the newest cycles to see how many future slots are already scheduled." },
  { subject := .command "tracker_check_cycle_replenishment_window"
    purpose := "Check the calendar window before appending the team's needed cycles." },
  { subject := .input "tracker_check_cycle_replenishment_window" "window_start"
    label := "First instant of the generation plan" },
  { subject := .input "tracker_check_cycle_replenishment_window" "window_end"
    label := "Expiry of the generation plan" },
  { subject := .view "tracker_issue_placement_nodes"
    purpose := "Find the issue's structural node to resolve its nearest project or milestone." },
  label (.field "tracker_agent_session" "item") "item",
  label (.field "tracker_agent_session" "root") "root",
  label (.field "tracker_agent_session" "holder") "holder",
  label (.field "tracker_agent_session" "worker") "worker",
  label (.field "tracker_agent_session" "model") "model",
  label (.field "tracker_agent_session" "state") "state",
  label (.field "tracker_agent_session" "lease_seconds") "lease_seconds" "seconds",
  label (.field "tracker_agent_session" "lease_until") "lease_until",
  label (.field "tracker_agent_session" "claimed_at") "claimed_at",
  label (.field "tracker_agent_session" "ended_at") "ended_at",
  label (.field "tracker_agent_session" "end_reason") "end_reason",
  label (.field "tracker_agent_activity" "root") "root",
  label (.field "tracker_agent_activity" "item") "item",
  label (.field "tracker_agent_activity" "actor_id") "actor_id",
  label (.field "tracker_agent_activity" "worker") "worker",
  label (.field "tracker_agent_activity" "model") "model",
  label (.field "tracker_agent_activity" "action") "action",
  label (.field "tracker_agent_activity" "occurred_at") "occurred_at",
  label (.field "tracker_agent_activity" "note") "note",
  label (.field "tracker_agent_activity" "session") "session",
  label (.field "tracker_agent_evidence" "item") "item",
  label (.field "tracker_agent_evidence" "entry") "entry",
  label (.field "tracker_agent_evidence" "pull_request") "pull_request",
  label (.field "tracker_agent_evidence" "actor_id") "actor_id",
  label (.field "tracker_agent_evidence" "worker") "worker",
  label (.field "tracker_agent_evidence" "model") "model",
  label (.field "tracker_agent_evidence" "recorded_at") "recorded_at",
  label (.input "agent_claim_item" "item") "item",
  label (.input "agent_claim_item" "worker") "worker",
  label (.input "agent_claim_item" "model") "model",
  label (.input "agent_claim_item" "lease_seconds") "lease_seconds" "seconds",
  label (.input "agent_claim_item" "state") "state",
  label (.input "agent_reclaim_item" "session") "session",
  label (.input "agent_reclaim_item" "worker") "worker",
  label (.input "agent_reclaim_item" "model") "model",
  label (.input "agent_reclaim_item" "lease_seconds") "lease_seconds" "seconds",
  label (.input "agent_reclaim_item" "state") "state",
  label (.input "agent_renew_claim" "session") "session",
  label (.input "agent_renew_claim" "worker") "worker",
  label (.input "agent_renew_claim" "model") "model",
  label (.input "agent_end_claim" "session") "session",
  label (.input "agent_end_claim" "worker") "worker",
  label (.input "agent_end_claim" "model") "model",
  label (.input "agent_end_claim" "note") "note",
  label (.input "agent_record_evidence" "session") "session",
  label (.input "agent_record_evidence" "worker") "worker",
  label (.input "agent_record_evidence" "model") "model",
  label (.input "agent_record_evidence" "evidence") "evidence",
  label (.input "agent_record_evidence" "pull_request") "pull_request",
  label (.input "agent_finish_item" "session") "session",
  label (.input "agent_finish_item" "worker") "worker",
  label (.input "agent_finish_item" "model") "model",
  label (.input "agent_finish_item" "evidence") "evidence",
  label (.input "agent_finish_item" "pull_request") "pull_request",
  label (.input "agent_finish_team_item" "session") "session",
  label (.input "agent_finish_team_item" "worker") "worker",
  label (.input "agent_finish_team_item" "model") "model",
  label (.input "agent_finish_team_item" "evidence") "evidence",
  label (.input "agent_finish_team_item" "pull_request") "pull_request",
  label (.input "agent_finish_team_item" "state") "state",
  label (.input "agent_update_item" "session") "session",
  label (.input "agent_update_item" "worker") "worker",
  label (.input "agent_update_item" "model") "model",
  label (.input "agent_update_item" "title") "title",
  label (.input "agent_update_item" "description") "description",
  label (.input "agent_update_item" "priority") "priority" "priority levels",
  label (.input "agent_update_item" "metadata") "metadata",
  label (.input "agent_create_item" "root") "root",
  label (.input "agent_create_item" "worker") "worker",
  label (.input "agent_create_item" "model") "model",
  label (.input "agent_create_item" "title") "title",
  label (.input "agent_create_item" "description") "description",
  label (.input "agent_create_item" "priority") "priority" "priority levels",
  label (.input "agent_create_item" "metadata") "metadata",
  label (.input "agent_comment_item" "item") "item",
  label (.input "agent_comment_item" "body") "body",
  label (.input "agent_comment_item" "parent") "parent",
  label (.input "agent_comment_item" "worker") "worker",
  label (.input "agent_comment_item" "model") "model",
  label (.field "tracker_item" "agent_session") "Most recent agent session",
  label (.field "tracker_item" "agent_worker") "Most recent agent assignee",
  label (.field "tracker_item" "agent_metadata") "Agent progress metadata",
  label (.field "tracker_item" "active_agent_sessions") "Active agent sessions" "sessions",
  purpose (.total "tracker_item" "active_agent_sessions") "Keep one active session per issue.",
  purpose (.command "agent_claim_item") "Claim a ready issue for one agent.",
  purpose (.command "agent_reclaim_item") "Close an expired lease and claim its issue atomically.",
  purpose (.command "agent_renew_claim") "Extend a live lease from the current time.",
  purpose (.command "agent_end_claim") "Release the current lease and record the outcome.",
  { subject := .command "agent_record_evidence"
    purpose := "Attach a new evidence entry and optional pull request to this issue." },
  purpose (.command "agent_finish_item") "Complete a teamless issue with new evidence.",
  { subject := .command "agent_finish_team_item"
    purpose := "Move an issue to its team's completed state with new evidence." },
  purpose (.command "agent_update_item") "Save issue content and renew the holder's lease.",
  purpose (.command "agent_create_item") "File an issue in the workspace backlog.",
  { subject := .command "agent_comment_item"
    purpose := "Add a comment and record the authenticated agent's activity." },
  purpose (.view "agent_ready_items") "Find issues ready for an agent to claim.",
  purpose (.view "agent_recent_items") "Read issues from latest update to oldest.",
  purpose (.view "agent_created_items") "Read issues from newest to oldest.",
  purpose (.view "agent_live_sessions") "List active sessions in lease order.",
  purpose (.view "agent_activity") "Read recent agent actions across issues.",
  purpose (.view "agent_item_activity") "Read an issue's agent actions.",
  purpose (.view "agent_item_evidence") "Read an issue's recorded evidence and pull requests."]

/-! ## Actors -/

def actors : List Actor := [
  { id := "work_agent"
    name := "Work agent"
    kind := .service
    calls := ["agent_claim_item", "agent_reclaim_item", "agent_renew_claim", "agent_end_claim",
        "agent_record_evidence", "agent_finish_item", "agent_finish_team_item", "agent_update_item",
        "agent_create_item", "agent_comment_item"]
    reads := [("tracker_item", "agent_session")] }]

/-! ## Flows -/

def flows : List Flow := [
  { id := "agent_claim_item"
    name := "Claim work"
    sentence := "One agent takes the issue and starts work if it has yet to begin."
    main := false
    starts := .actor "work_agent"
    ends := [.field "tracker_item" "state", .field "tracker_item" "status"]
    decisions := ["agent_claim_item_status", "agent_claim_item_state"] },
  { id := "agent_reclaim_item"
    name := "Take over expired work"
    sentence := "One agent takes the issue and starts work if it has yet to begin."
    main := false
    starts := .actor "work_agent"
    ends := [.field "tracker_item" "state", .field "tracker_item" "status"]
    decisions := ["agent_reclaim_item_status", "agent_reclaim_item_state"] },
  { id := "agent_update_item"
    name := "Update claimed work"
    sentence := "The agent saves the supplied changes and renews the lease."
    main := false
    starts := .actor "work_agent"
    ends := [.field "tracker_item" "title", .field "tracker_item" "description",
        .field "tracker_item" "priority", .field "tracker_item" "agent_metadata"]
    decisions := ["agent_update_item_title", "agent_update_item_description",
        "agent_update_item_priority", "agent_update_item_agent_metadata"] }]

end Agents

end Curvier
