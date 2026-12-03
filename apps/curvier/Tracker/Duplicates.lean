import Tracker.Blockers

/-!
# Duplicate paths

Marking an issue as a duplicate of another along a checked path, restoring and removing
that mark, and the receipts of those changes.
-/

open Memex Memex.KernelApp Memex.KernelAppStd Memex.DerivedTypes

namespace Curvier

/-! Expressions and checks that several commands share. -/

def duplicatePathWorkspace : Check :=
  check "duplicate_path_workspace" "Choose issues in the same workspace."
    (eq (f "t.graph") (f "g.id"))

def duplicatePathSelf : Check :=
  check "duplicate_path_self" "Choose a different canonical issue." (neg (eq (f "n.id") (f "t.id")))

def duplicateSourceActive : Check :=
  check "duplicate_source_active" "Remove the issue's current duplicate relation first."
    (neg (isSet (f "n.active_link")))

def duplicatePathClosed : Check :=
  check "duplicate_path_closed" "Start a new duplicate path check." (fieldIs "p.phase" "open")

def duplicatePathStale : Check :=
  check "duplicate_path_stale" "The duplicate graph changed. Check the current path again."
    (eq (f "p.graph_revision") (f "g.revision"))

def duplicatePathIncomplete : Check :=
  check "duplicate_path_incomplete" "Follow the canonical chain to its end first."
    (neg (isSet (f "p.cursor")))

def duplicateSourceDeleted : Check :=
  check "duplicate_source_deleted" "Restore the issue before marking it as a duplicate."
    (neg (f "s.deleted"))

def duplicateTargetDeleted : Check :=
  check "duplicate_target_deleted" "Choose a canonical issue outside Trash." (neg (f "u.deleted"))

def duplicateRequiresRestore : Check :=
  check "duplicate_requires_restore" "Restore the removed link selected by this check."
    (neg (isSet (f "p.restore_link")))

def duplicateStatusFanout : Check :=
  check "duplicate_status_fanout" "This issue has reached the link limit for status updates."
    (lt (f "s.retained_outgoing_relations") (int 128))

def duplicateWorkflowStateRequired : Expr := eq (isSet (f "s.team")) (isSet (f "w.id"))

def duplicateStateRequired : Check :=
  check "duplicate_workflow_state_required"
    "Use the team's protected Duplicate state, or omit it for a teamless issue."
    duplicateWorkflowStateRequired

def duplicateStateIdentity : Expr :=
  both (fieldIs "w.key" "duplicate") (fieldIs "w.status" "canceled")

def duplicateSystemState : Expr := both (f "w.active") (both (f "w.system") duplicateStateIdentity)

def duplicateProtectedStateForTeam : Expr :=
  both (eq (f "w.team") (f "s.team")) duplicateSystemState

def duplicateWorkflowStateValid : Expr :=
  either (neg (isSet (f "s.team"))) duplicateProtectedStateForTeam

def duplicateWorkflowStateInvalid : Check :=
  check "duplicate_workflow_state_invalid"
    "Use the protected Duplicate state from this issue's team."
    duplicateWorkflowStateValid

def duplicateWorkflowSourceUnmarked : Expr :=
  either (neg (isSet (f "w.id"))) (neg (eq (f "s.state") (f "w.id")))

def duplicateWorkflowSourceAlreadyMarked : Check :=
  check "duplicate_workflow_source_already_marked"
    "Remove the existing Duplicate state before marking the issue."
    duplicateWorkflowSourceUnmarked

def duplicateRelationKind : Check :=
  check "duplicate_relation_kind" "Choose a duplicate relation." (fieldIs "r.kind" "duplicate")

def duplicateRelationSource : Check :=
  check "duplicate_relation_source" "Use the original source issue." (eq (f "r.source") (f "s.id"))

def duplicateRelationTarget : Check :=
  check "duplicate_relation_target" "Use the original canonical issue."
    (eq (f "r.target") (f "u.id"))

def restoredDuplicateRelationRevision : Check :=
  check "duplicate_relation_revision" "Reload the duplicate relation before editing it."
    (eq (f "r.revision") (f "p.restore_revision"))

def duplicateLinkActive : Check :=
  check "duplicate_link_active" "Choose a removed duplicate relation." (neg (f "r.active"))

def duplicateRelationRevision : Check :=
  check "duplicate_relation_revision" "Reload the duplicate relation before editing it."
    (eq (f "r.revision") (f "input.expected_revision"))

def duplicatePathWrongTarget : Check :=
  check "duplicate_path_wrong_target" "Use the issue's current canonical target."
    (eq (f "t.id") (f "n.parent"))

def duplicateLinkInactive : Check :=
  check "duplicate_link_inactive" "Choose an active duplicate relation." (f "r.active")

def duplicateMarkedBinding : Expr :=
  either (neg (isSet (f "s.team"))) (eq (f "s.state") (f "n.duplicate_state"))

def duplicateIssueStillMarked : Expr := both (fieldIs "s.status" "canceled") duplicateMarkedBinding

def duplicateUseRestoredState : Expr := both (isSet (f "s.team")) duplicateIssueStillMarked

def duplicateWorkflowRestoreStateRequired : Check :=
  check "duplicate_workflow_restore_state_required"
    "Restore an issue that still has its protected Duplicate state."
    duplicateUseRestoredState

def duplicateWorkflowRestoreStateValid : Expr :=
  both (eq (f "w.team") (f "s.team")) (both (f "w.active") (neg (f "w.system")))

def duplicateWorkflowRestoreStateInvalid : Check :=
  check "duplicate_workflow_restore_state_invalid"
    "Choose an active ordinary state from the source issue's team."
    duplicateWorkflowRestoreStateValid

def duplicateWorkflowRestoreStateChanged : Check :=
  check "duplicate_workflow_restore_state_changed"
    "Use the workflow state recorded before marking this issue Duplicate."
    (eq (f "w.id") (f "n.previous_state"))

def duplicateTeamlessRestore : Expr := both (neg (isSet (f "s.team"))) duplicateIssueStillMarked

def duplicateWorkflowRestoreTeamless : Check :=
  check "duplicate_workflow_restore_teamless"
    "Use this removal for a canceled issue without a team."
    duplicateTeamlessRestore

def duplicateStateAlreadyChanged : Expr := neg duplicateIssueStillMarked

def duplicateWorkflowStillMarked : Check :=
  check "duplicate_workflow_still_marked"
    "Restore the earlier workflow when removing an issue's current Duplicate state."
    duplicateStateAlreadyChanged

def duplicateWorkflowPriorActive : Check :=
  check "duplicate_workflow_prior_active" "Use the earlier workflow state while it is active."
    (neg (f "a.active"))

def duplicateWorkflowPriorTeam : Check :=
  check "duplicate_workflow_prior_team"
    "Use the earlier workflow state from the source issue's team."
    (eq (f "a.team") (f "s.team"))

def duplicateWorkflowCatalogChanged : Check :=
  check "duplicate_workflow_catalog_changed"
    "Reload the team's workflow before choosing the previous state."
    (eq (f "q.workflow_revision") (f "input.workflow_revision"))

def duplicateWorkflowReplacementArchiving : Check :=
  check "duplicate_workflow_replacement_archiving"
    "Finish archiving the selected workflow state before using it."
    (neg (isSet (f "w.archive_pending")))

def duplicateWorkflowReplacementChanged : Check :=
  check "duplicate_workflow_replacement_changed"
    "Use the active replacement of the earlier workflow state."
    (eq (f "a.replaced_by") (f "w.id"))

def duplicateWorkflowReplacementAvailable : Check :=
  check "duplicate_workflow_replacement_available"
    "Use the earlier workflow state's active replacement."
    (neg (f "v.active"))

def duplicateWorkflowDefaultWrongCategory : Check :=
  check "duplicate_workflow_default_wrong_category"
    "Use the effective default for the earlier workflow category."
    (eq (f "w.category") (f "a.category"))

namespace Duplicates

/-! ## Record types -/

def trackerDuplicateGraph : RecordType where
  id := "tracker_duplicate_graph"
  fields := [ref "root" "tracker_root", fld "root_id" .uuid true, fld "revision" .int true]
  uniques := [["root_id"]]
  queryable := ["root_id"]

def trackerDuplicatePathNode : RecordType where
  id := "tracker_duplicate_path_node"
  fields := [ref "graph" "tracker_duplicate_graph", ref "item" "tracker_item",
    fld "item_id" .uuid true, fld "parent" .uuid, ref "active_link" "tracker_issue_relation" false,
    ref "previous_state" "tracker_state" false, fld "previous_status" .str,
    ref "duplicate_state" "tracker_state" false]
  uniques := [["item_id"]]
  queryable := ["item_id"]

def trackerDuplicatePathCheck : RecordType where
  id := "tracker_duplicate_path_check"
  fields := [ref "graph" "tracker_duplicate_graph", ref "source" "tracker_duplicate_path_node",
    ref "target" "tracker_duplicate_path_node", ref "cursor" "tracker_duplicate_path_node" false,
    fld "graph_revision" .int true, choice "phase" ["open", "accepted"],
    ref "restore_link" "tracker_issue_relation" false, fld "restore_revision" .int]

def trackerDuplicateRelationReceipt : RecordType where
  id := "tracker_duplicate_relation_receipt"
  fields := [ref "item" "tracker_item", fld "data" .text true]

def types : List RecordType := [
  trackerDuplicateGraph, trackerDuplicatePathNode, trackerDuplicatePathCheck,
  trackerDuplicateRelationReceipt]

/-! ## Commands -/

def trackerCreateDuplicateGraph : Command where
  name := "tracker_create_duplicate_graph"
  roles := ["owner"]
  params := [refParam "root" "tracker_root"]
  bindings := [bindInput "w" "tracker_root" "root"]
  effects := [
    .create "g" "tracker_duplicate_graph" [("root", f "w.id"), ("root_id", f "w.id"),
      ("revision", int 0)]]

def trackerRegisterPathNode : Command where
  name := "tracker_register_path_node"
  roles := ["owner"]
  params := [refParam "graph" "tracker_duplicate_graph", refParam "item" "tracker_item"]
  bindings := [bindInput "g" "tracker_duplicate_graph" "graph", bindInput "i" "tracker_item" "item"]
  checks := [check "duplicate_node_issue" "Choose an issue." (fieldIs "i.kind" "issue"),
    check "duplicate_node_workspace" "Choose an issue in this workspace."
      (eq (f "i.root") (f "g.root"))]
  effects := [
    .create "n" "tracker_duplicate_path_node" [("graph", f "g.id"), ("item", f "i.id"),
      ("item_id", f "i.id")]]

def trackerBeginDuplicatePath : Command where
  name := "tracker_begin_duplicate_path"
  roles := ["owner"]
  params := [refParam "node" "tracker_duplicate_path_node",
    refParam "target" "tracker_duplicate_path_node",
    refParam "relation" "tracker_issue_relation" false, param "expected_revision" .int false]
  bindings := [bindInput "n" "tracker_duplicate_path_node" "node",
    bindInput "t" "tracker_duplicate_path_node" "target",
    bindField "g" "tracker_duplicate_graph" "n" "graph"]
  checks := [duplicatePathWorkspace, duplicatePathSelf, duplicateSourceActive,
    check "duplicate_restore_inputs" "Supply a removed link and its revision together."
      blockerRestoreInputsPaired]
  effects := [
    .create "proof" "tracker_duplicate_path_check" [("graph", f "g.id"), ("source", f "n.id"),
      ("target", f "t.id"), ("cursor", f "t.id"), ("graph_revision", f "g.revision"),
      ("phase", str "open"), ("restore_link", f "input.relation"),
      ("restore_revision", f "input.expected_revision")]]

def trackerFollowDuplicatePath : Command where
  name := "tracker_follow_duplicate_path"
  roles := ["owner"]
  params := [refParam "proof" "tracker_duplicate_path_check",
    refParam "cursor" "tracker_duplicate_path_node"]
  bindings := [bindInput "p" "tracker_duplicate_path_check" "proof",
    bindField "g" "tracker_duplicate_graph" "p" "graph",
    bindInput "c" "tracker_duplicate_path_node" "cursor"]
  checks := [duplicatePathClosed, duplicatePathStale,
    check "duplicate_path_skip" "Follow the canonical issue currently being checked."
      (eq (f "p.cursor") (f "c.id")),
    check "duplicate_path_cycle" "This canonical link would make a duplicate cycle."
      (neg (eq (f "c.parent") (f "p.source")))]
  effects := [.update "p" [("cursor", f "c.parent")]]

def trackerCreateDuplicatePath : Command where
  name := "tracker_create_duplicate_path"
  roles := ["owner"]
  params := [refParam "proof" "tracker_duplicate_path_check",
    refParam "state" "tracker_state" false]
  bindings := [bindInput "p" "tracker_duplicate_path_check" "proof",
    bindField "g" "tracker_duplicate_graph" "p" "graph",
    bindField "n" "tracker_duplicate_path_node" "p" "source",
    bindField "t" "tracker_duplicate_path_node" "p" "target",
    bindField "s" "tracker_item" "n" "item", bindField "u" "tracker_item" "t" "item",
    bindInput "w" "tracker_state" "state" (optional := true)]
  checks := [duplicatePathClosed, duplicatePathStale, duplicatePathWorkspace, duplicatePathSelf,
    duplicateSourceActive, duplicatePathIncomplete, duplicateSourceDeleted, duplicateTargetDeleted,
    duplicateRequiresRestore, duplicateStatusFanout, duplicateStateRequired,
    duplicateWorkflowStateInvalid, duplicateWorkflowSourceAlreadyMarked]
  effects := [
    .create "r" "tracker_issue_relation" [("root", f "g.root"), ("source", f "s.id"),
      ("target", f "u.id"), ("source_key", f "s.position"), ("target_key", f "u.position"),
      ("kind", str "duplicate"), ("active", .lit (.bool true)), ("revision", int 1),
      ("created_by", f "actor"), ("created_at", f "now"), ("updated_at", f "now")],
    .update "n" [("parent", f "t.id"), ("active_link", f "r.id"), ("previous_state", f "s.state"),
      ("previous_status", f "s.status"), ("duplicate_state", f "w.id")],
    .update "g" [("revision", plus "g.revision" (int 1))], .update "p" [("phase", str "accepted")],
    .update "s" [("status", str "canceled"), ("state", f "w.id"), ("updated_at", f "now"),
      ("duplicate_canonical", f "u.id")]]

def trackerRestoreDuplicatePath : Command where
  name := "tracker_restore_duplicate_path"
  roles := ["owner"]
  params := [refParam "proof" "tracker_duplicate_path_check",
    refParam "state" "tracker_state" false]
  bindings := [bindInput "p" "tracker_duplicate_path_check" "proof",
    bindField "g" "tracker_duplicate_graph" "p" "graph",
    bindField "n" "tracker_duplicate_path_node" "p" "source",
    bindField "t" "tracker_duplicate_path_node" "p" "target",
    bindField "s" "tracker_item" "n" "item", bindField "u" "tracker_item" "t" "item",
    bindField "r" "tracker_issue_relation" "p" "restore_link",
    bindInput "w" "tracker_state" "state" (optional := true)]
  checks := [duplicatePathClosed, duplicatePathStale, duplicatePathWorkspace, duplicatePathSelf,
    duplicateSourceActive, duplicatePathIncomplete, duplicateSourceDeleted, duplicateTargetDeleted,
    duplicateRelationKind, duplicateRelationSource, duplicateRelationTarget,
    restoredDuplicateRelationRevision, duplicateLinkActive, duplicateStateRequired,
    duplicateWorkflowStateInvalid, duplicateWorkflowSourceAlreadyMarked]
  effects := [
    .update "r" [("active", .lit (.bool true)), ("updated_at", f "now"),
      ("revision", plus "r.revision" (int 1))],
    .update "n" [("parent", f "t.id"), ("active_link", f "r.id"), ("previous_state", f "s.state"),
      ("previous_status", f "s.status"), ("duplicate_state", f "w.id")],
    .update "g" [("revision", plus "g.revision" (int 1))], .update "p" [("phase", str "accepted")],
    .update "s" [("status", str "canceled"), ("state", f "w.id"), ("updated_at", f "now"),
      ("duplicate_canonical", f "u.id")]]

def trackerRemoveDuplicatePath : Command where
  name := "tracker_remove_duplicate_path"
  roles := ["owner"]
  params := [refParam "node" "tracker_duplicate_path_node",
    refParam "target" "tracker_duplicate_path_node", param "expected_revision" .int,
    refParam "state" "tracker_state" false]
  bindings := [bindInput "n" "tracker_duplicate_path_node" "node",
    bindField "g" "tracker_duplicate_graph" "n" "graph", bindField "s" "tracker_item" "n" "item",
    bindInput "t" "tracker_duplicate_path_node" "target", bindField "u" "tracker_item" "t" "item",
    bindField "r" "tracker_issue_relation" "n" "active_link",
    bindInput "w" "tracker_state" "state" (optional := true)]
  checks := [duplicateRelationKind, duplicateRelationSource, duplicateRelationTarget,
    duplicateRelationRevision, duplicatePathWrongTarget, duplicateLinkInactive,
    duplicateWorkflowRestoreStateRequired, duplicateWorkflowRestoreStateInvalid,
    duplicateWorkflowRestoreStateChanged]
  effects := [
    .update "r" [("active", .lit (.bool false)), ("updated_at", f "now"),
      ("revision", plus "r.revision" (int 1))],
    .update "n" [("parent", .lit .none), ("active_link", .lit .none),
      ("previous_state", .lit .none), ("previous_status", .lit .none),
      ("duplicate_state", .lit .none)],
    .update "g" [("revision", plus "g.revision" (int 1))],
    .update "s" [("updated_at", f "now"), ("state", f "w.id"), ("status", f "w.status"),
      ("duplicate_canonical", .lit .none)]]

def trackerRemoveDuplicatePathTeamless : Command where
  name := "tracker_remove_duplicate_path_teamless"
  roles := ["owner"]
  params := [refParam "node" "tracker_duplicate_path_node",
    refParam "target" "tracker_duplicate_path_node", param "expected_revision" .int]
  bindings := [bindInput "n" "tracker_duplicate_path_node" "node",
    bindField "g" "tracker_duplicate_graph" "n" "graph", bindField "s" "tracker_item" "n" "item",
    bindInput "t" "tracker_duplicate_path_node" "target", bindField "u" "tracker_item" "t" "item",
    bindField "r" "tracker_issue_relation" "n" "active_link"]
  checks := [duplicateRelationKind, duplicateRelationSource, duplicateRelationTarget,
    duplicateRelationRevision, duplicatePathWrongTarget, duplicateLinkInactive,
    duplicateWorkflowRestoreTeamless]
  effects := [
    .update "r" [("active", .lit (.bool false)), ("updated_at", f "now"),
      ("revision", plus "r.revision" (int 1))],
    .update "n" [("parent", .lit .none), ("active_link", .lit .none),
      ("previous_state", .lit .none), ("previous_status", .lit .none),
      ("duplicate_state", .lit .none)],
    .update "g" [("revision", plus "g.revision" (int 1))],
    .update "s" [("updated_at", f "now"), ("status", f "n.previous_status"),
      ("duplicate_canonical", .lit .none)]]

def trackerRemoveDuplicatePathKeepState : Command where
  name := "tracker_remove_duplicate_path_keep_state"
  roles := ["owner"]
  params := [refParam "node" "tracker_duplicate_path_node",
    refParam "target" "tracker_duplicate_path_node", param "expected_revision" .int]
  bindings := [bindInput "n" "tracker_duplicate_path_node" "node",
    bindField "g" "tracker_duplicate_graph" "n" "graph", bindField "s" "tracker_item" "n" "item",
    bindInput "t" "tracker_duplicate_path_node" "target", bindField "u" "tracker_item" "t" "item",
    bindField "r" "tracker_issue_relation" "n" "active_link"]
  checks := [duplicateRelationKind, duplicateRelationSource, duplicateRelationTarget,
    duplicateRelationRevision, duplicatePathWrongTarget, duplicateLinkInactive,
    duplicateWorkflowStillMarked]
  effects := [
    .update "r" [("active", .lit (.bool false)), ("updated_at", f "now"),
      ("revision", plus "r.revision" (int 1))],
    .update "n" [("parent", .lit .none), ("active_link", .lit .none),
      ("previous_state", .lit .none), ("previous_status", .lit .none),
      ("duplicate_state", .lit .none)],
    .update "g" [("revision", plus "g.revision" (int 1))],
    .update "s" [("updated_at", f "now"), ("duplicate_canonical", .lit .none)]]

def trackerRemoveDuplicateWithReplacement : Command where
  name := "tracker_remove_duplicate_with_replacement"
  roles := ["owner"]
  params := [refParam "node" "tracker_duplicate_path_node",
    refParam "target" "tracker_duplicate_path_node", param "expected_revision" .int,
    refParam "state" "tracker_state" false, param "workflow_revision" .int]
  bindings := [bindInput "n" "tracker_duplicate_path_node" "node",
    bindField "g" "tracker_duplicate_graph" "n" "graph", bindField "s" "tracker_item" "n" "item",
    bindInput "t" "tracker_duplicate_path_node" "target", bindField "u" "tracker_item" "t" "item",
    bindField "r" "tracker_issue_relation" "n" "active_link",
    bindInput "w" "tracker_state" "state" (optional := true),
    bindField "a" "tracker_state" "n" "previous_state", bindField "q" "tracker_team" "s" "team"]
  checks := [duplicateRelationKind, duplicateRelationSource, duplicateRelationTarget,
    duplicateRelationRevision, duplicatePathWrongTarget, duplicateLinkInactive,
    duplicateWorkflowRestoreStateRequired, duplicateWorkflowRestoreStateInvalid,
    duplicateWorkflowPriorActive, duplicateWorkflowPriorTeam, duplicateWorkflowCatalogChanged,
    duplicateWorkflowReplacementArchiving, duplicateWorkflowReplacementChanged]
  effects := [
    .update "r" [("active", .lit (.bool false)), ("updated_at", f "now"),
      ("revision", plus "r.revision" (int 1))],
    .update "n" [("parent", .lit .none), ("active_link", .lit .none),
      ("previous_state", .lit .none), ("previous_status", .lit .none),
      ("duplicate_state", .lit .none)],
    .update "g" [("revision", plus "g.revision" (int 1))],
    .update "s" [("updated_at", f "now"), ("state", f "w.id"), ("status", f "w.status"),
      ("duplicate_canonical", .lit .none)]]

def trackerRemoveDuplicateWithDefault : Command where
  name := "tracker_remove_duplicate_with_default"
  roles := ["owner"]
  params := [refParam "node" "tracker_duplicate_path_node",
    refParam "target" "tracker_duplicate_path_node", param "expected_revision" .int,
    refParam "state" "tracker_state" false, param "workflow_revision" .int]
  bindings := [bindInput "n" "tracker_duplicate_path_node" "node",
    bindField "g" "tracker_duplicate_graph" "n" "graph", bindField "s" "tracker_item" "n" "item",
    bindInput "t" "tracker_duplicate_path_node" "target", bindField "u" "tracker_item" "t" "item",
    bindField "r" "tracker_issue_relation" "n" "active_link",
    bindInput "w" "tracker_state" "state" (optional := true),
    bindField "a" "tracker_state" "n" "previous_state", bindField "q" "tracker_team" "s" "team",
    bindField "v" "tracker_state" "a" "replaced_by" (optional := true)]
  checks := [duplicateRelationKind, duplicateRelationSource, duplicateRelationTarget,
    duplicateRelationRevision, duplicatePathWrongTarget, duplicateLinkInactive,
    duplicateWorkflowRestoreStateRequired, duplicateWorkflowRestoreStateInvalid,
    duplicateWorkflowPriorActive, duplicateWorkflowPriorTeam, duplicateWorkflowCatalogChanged,
    duplicateWorkflowReplacementArchiving, duplicateWorkflowReplacementAvailable,
    duplicateWorkflowDefaultWrongCategory]
  effects := [
    .update "r" [("active", .lit (.bool false)), ("updated_at", f "now"),
      ("revision", plus "r.revision" (int 1))],
    .update "n" [("parent", .lit .none), ("active_link", .lit .none),
      ("previous_state", .lit .none), ("previous_status", .lit .none),
      ("duplicate_state", .lit .none)],
    .update "g" [("revision", plus "g.revision" (int 1))],
    .update "s" [("updated_at", f "now"), ("state", f "w.id"), ("status", f "w.status"),
      ("duplicate_canonical", .lit .none)]]

def trackerRecordDuplicateRelationReceipt : Command where
  name := "tracker_record_duplicate_relation_receipt"
  roles := ["owner"]
  params := [refParam "item" "tracker_item", param "data" .text]
  bindings := [bindInput "i" "tracker_item" "item"]
  checks := [
    check "duplicate_receipt_wrong_kind" "Use the source issue for this duplicate receipt."
      (fieldIs "i.kind" "issue")]
  effects := [
    .create "receipt" "tracker_duplicate_relation_receipt" [("item", f "i.id"),
      ("data", f "input.data")]]

def commands : List Command := [
  trackerCreateDuplicateGraph, trackerRegisterPathNode, trackerBeginDuplicatePath,
  trackerFollowDuplicatePath, trackerCreateDuplicatePath, trackerRestoreDuplicatePath,
  trackerRemoveDuplicatePath, trackerRemoveDuplicatePathTeamless,
  trackerRemoveDuplicatePathKeepState, trackerRemoveDuplicateWithReplacement,
  trackerRemoveDuplicateWithDefault, trackerRecordDuplicateRelationReceipt]

/-! ## Conditions -/

def conditions : List Condition := [
  { id := "duplicate_source_teamless"
    meaning := "The issue has no team."
    holds := .expr (neg (isSet (f "s.team")))
    examples := [{ env := [], holds := true }, { env := [("s.team", .str "team")], holds := false }] },
  { id := "duplicate_state_omitted"
    meaning := "No workflow state was supplied."
    holds := .expr (neg (isSet (f "w.id")))
    examples := [{ env := [], holds := true }, { env := [("w.id", .str "state")], holds := false }] },
  { id := "duplicate_state_identity"
    meaning := "Duplicate uses the reserved key and Canceled compatibility status."
    holds := .expr duplicateStateIdentity
    examples := [
        { env := [("w.key", .str "duplicate"), ("w.status", .str "canceled")], holds := true },
        { env := [], holds := false }] },
  { id := "duplicate_system_state"
    meaning := "The protected Duplicate state is active."
    holds := .expr duplicateSystemState
    examples := [
        { env := [("w.key", .str "duplicate"), ("w.status", .str "canceled"),
              ("w.active", .bool true), ("w.system", .bool true)]
          holds := true },
        { env := [], holds := false }] },
  { id := "duplicate_protected_state_for_team"
    meaning := "The protected Duplicate state belongs to the source issue's team."
    holds := .expr duplicateProtectedStateForTeam
    examples := [
        { env := [("w.key", .str "duplicate"), ("w.status", .str "canceled"),
              ("w.active", .bool true), ("w.system", .bool true), ("w.team", .str "team"),
              ("s.team", .str "team")]
          holds := true },
        { env := [("w.team", .str "other"), ("s.team", .str "team")], holds := false }] },
  { id := "duplicate_marked_binding"
    meaning := "A team issue still uses the protected state written by this relation."
    holds := .expr duplicateMarkedBinding
    examples := [
        { env := [("s.team", .str "team"), ("s.status", .str "canceled"),
              ("s.state", .str "duplicate"), ("n.duplicate_state", .str "duplicate")]
          holds := true },
        { env := [("s.team", .str "team"), ("s.state", .str "done"),
              ("n.duplicate_state", .str "duplicate")]
          holds := false }] },
  { id := "duplicate_ordinary_state"
    meaning := "The restored workflow state is active and ordinary."
    holds := .expr (both (f "w.active") (neg (f "w.system")))
    examples := [{ env := [("w.active", .bool true), ("w.system", .bool false)], holds := true },
        { env := [], holds := false }] },
  { id := "duplicate_workflow_state_required"
    meaning := "A team issue needs a protected workflow state."
    holds := .expr duplicateWorkflowStateRequired
    examples := [{ env := [], holds := true }, { env := [("s.team", .str "team")], holds := false }] },
  { id := "duplicate_workflow_state_valid"
    meaning := "The workflow state is the team's protected Duplicate state."
    holds := .expr duplicateWorkflowStateValid
    examples := [{ env := [], holds := true }, { env := [("s.team", .str "team")], holds := false }] },
  { id := "duplicate_workflow_source_unmarked"
    meaning := "The source issue has no existing protected Duplicate state."
    holds := .expr duplicateWorkflowSourceUnmarked
    examples := [{ env := [], holds := true },
        { env := [("s.state", .str "D"), ("w.id", .str "D")], holds := false }] },
  { id := "duplicate_issue_still_marked"
    meaning := "The issue still has the status written when the duplicate link was made."
    holds := .expr duplicateIssueStillMarked
    examples := [
        { env := [("s.team", .str "team"), ("s.status", .str "canceled"),
              ("s.state", .str "duplicate"), ("n.duplicate_state", .str "duplicate")]
          holds := true },
        { env := [("s.status", .str "done")], holds := false }] },
  { id := "duplicate_use_restored_state"
    meaning := "A marked team issue needs its earlier state when its duplicate link is removed."
    holds := .expr duplicateUseRestoredState
    examples := [
        { env := [("s.team", .str "team"), ("s.status", .str "canceled"),
              ("s.state", .str "duplicate"), ("n.duplicate_state", .str "duplicate")]
          holds := true },
        { env := [("s.status", .str "canceled")], holds := false }] },
  { id := "duplicate_teamless_restore"
    meaning := "A canceled issue without a team still has its duplicate status."
    holds := .expr duplicateTeamlessRestore
    examples := [{ env := [("s.status", .str "canceled")], holds := true },
        { env := [("s.team", .str "team"), ("s.status", .str "canceled"),
              ("s.state", .str "duplicate"), ("n.duplicate_state", .str "duplicate")]
          holds := false }] },
  { id := "duplicate_state_already_changed"
    meaning := "An ordinary workflow edit superseded the duplicate state."
    holds := .expr duplicateStateAlreadyChanged
    examples := [{ env := [("s.status", .str "done")], holds := true },
        { env := [("s.team", .str "team"), ("s.status", .str "canceled"),
              ("s.state", .str "duplicate"), ("n.duplicate_state", .str "duplicate")]
          holds := false }] },
  { id := "duplicate_workflow_restore_state_valid"
    meaning := "The restored state is active, ordinary, and from the source team."
    holds := .expr duplicateWorkflowRestoreStateValid
    examples := [
        { env := [("w.active", .bool true), ("w.system", .bool false), ("s.team", .str "team"),
              ("w.team", .str "team")]
          holds := true },
        { env := [], holds := false }] },
  { id := "duplicate_status_change_requested"
    meaning := "The edit explicitly requests a workflow state or status."
    holds := .expr duplicateStatusChangeRequested
    examples := [{ env := [("input.state", .str "started")], holds := true },
        { env := [], holds := false }] },
  { id := "duplicate_allows_ordinary_edit"
    meaning := "A marked duplicate may receive content edits. A workflow change must retire its relation."
    holds := .expr duplicateAllowsOrdinaryEdit
    examples := [{ env := [("i.duplicate_canonical", .str "target")], holds := true },
        { env := [("i.duplicate_canonical", .str "target"), ("input.status", .str "done")]
          holds := false }] }]

/-! ## Labels and purposes -/

def notes : List Note := [
  label (.field "tracker_duplicate_graph" "root") "Workspace of the duplicate graph",
  label (.field "tracker_duplicate_graph" "root_id") "Workspace of the duplicate graph",
  label (.field "tracker_duplicate_graph" "revision") "Revision of the duplicate graph" "revisions",
  label (.field "tracker_duplicate_path_node" "graph") "Workspace duplicate graph",
  label (.field "tracker_duplicate_path_node" "item") "Issue represented by this node",
  label (.field "tracker_duplicate_path_node" "item_id") "Issue represented by this node",
  label (.field "tracker_duplicate_path_node" "parent") "Next node in the canonical chain",
  label (.field "tracker_duplicate_path_node" "active_link") "Currently active duplicate relation",
  label (.field "tracker_duplicate_path_check" "graph") "Workspace duplicate graph",
  label (.field "tracker_duplicate_path_check" "source") "Issue proposed as a duplicate",
  label (.field "tracker_duplicate_path_check" "target") "Issue proposed as canonical",
  label (.field "tracker_duplicate_path_check" "cursor") "Next node to verify",
  { subject := .field "tracker_duplicate_path_check" "graph_revision"
    label := "Revision of the duplicate graph"
    unit := some "revisions" },
  label (.field "tracker_duplicate_path_check" "phase") "Current state of the path check",
  { subject := .field "tracker_duplicate_path_check" "restore_link"
    label := "Historical duplicate relation to restore" },
  { subject := .field "tracker_duplicate_path_check" "restore_revision"
    label := "Last known revision of the historical duplicate relation"
    unit := some "revisions" },
  purpose (.command "tracker_create_duplicate_graph") "Initialize the workspace duplicate graph.",
  label (.input "tracker_create_duplicate_graph" "root") "Workspace of the duplicate graph",
  purpose (.command "tracker_register_path_node") "Register the unique duplicate node for an issue.",
  label (.input "tracker_register_path_node" "graph") "Workspace duplicate graph",
  label (.input "tracker_register_path_node" "item") "Issue to register",
  purpose (.command "tracker_begin_duplicate_path") "Start checking the canonical issue chain.",
  label (.input "tracker_begin_duplicate_path" "node") "Issue proposed as a duplicate",
  label (.input "tracker_begin_duplicate_path" "target") "Issue proposed as canonical",
  { subject := .input "tracker_begin_duplicate_path" "relation"
    label := "Historical duplicate relation to restore" },
  { subject := .input "tracker_begin_duplicate_path" "expected_revision"
    label := "Last known revision of the historical duplicate relation"
    unit := some "revisions" },
  { subject := .command "tracker_follow_duplicate_path"
    purpose := "Verify the next canonical issue recorded in the path." },
  label (.input "tracker_follow_duplicate_path" "proof") "Current duplicate path check",
  label (.input "tracker_follow_duplicate_path" "cursor") "Next node to verify",
  purpose (.command "tracker_create_duplicate_path") "Save a checked canonical duplicate link.",
  label (.input "tracker_create_duplicate_path" "proof") "Current duplicate path check",
  purpose (.command "tracker_restore_duplicate_path") "Restore a checked canonical duplicate link.",
  label (.input "tracker_restore_duplicate_path" "proof") "Current duplicate path check",
  { subject := .command "tracker_remove_duplicate_path"
    purpose := "Remove a canonical link and retain the original relation." },
  label (.input "tracker_remove_duplicate_path" "node") "Issue proposed as a duplicate",
  label (.input "tracker_remove_duplicate_path" "target") "Issue proposed as canonical",
  { subject := .input "tracker_remove_duplicate_path" "expected_revision"
    label := "Last known revision of the historical duplicate relation"
    unit := some "revisions" },
  label (.input "tracker_create_duplicate_path" "state") "Team workflow state after this change",
  label (.input "tracker_restore_duplicate_path" "state") "Team workflow state after this change",
  label (.input "tracker_remove_duplicate_path" "state") "Team workflow state after this change",
  { subject := .command "tracker_remove_duplicate_path_teamless"
    purpose := "Remove the link and restore the earlier teamless status." },
  label (.input "tracker_remove_duplicate_path_teamless" "node") "Issue proposed as a duplicate",
  label (.input "tracker_remove_duplicate_path_teamless" "target") "Issue proposed as canonical",
  { subject := .input "tracker_remove_duplicate_path_teamless" "expected_revision"
    label := "Last known revision of the historical duplicate relation"
    unit := some "revisions" },
  { subject := .command "tracker_remove_duplicate_path_keep_state"
    purpose := "Remove an obsolete link and preserve the newer workflow state." },
  label (.input "tracker_remove_duplicate_path_keep_state" "node") "Issue proposed as a duplicate",
  label (.input "tracker_remove_duplicate_path_keep_state" "target") "Issue proposed as canonical",
  { subject := .input "tracker_remove_duplicate_path_keep_state" "expected_revision"
    label := "Last known revision of the historical duplicate relation"
    unit := some "revisions" },
  { subject := .field "tracker_duplicate_path_node" "previous_state"
    label := "Workflow state before marking Duplicate" },
  { subject := .field "tracker_duplicate_path_node" "previous_status"
    label := "Compatibility status before marking Duplicate" },
  { subject := .field "tracker_duplicate_path_node" "duplicate_state"
    label := "Protected Duplicate workflow state" },
  { subject := .command "tracker_remove_duplicate_with_replacement"
    purpose := "Remove the duplicate and restore the earlier state's active replacement." },
  label (.input "tracker_remove_duplicate_with_replacement" "node") "Issue proposed as a duplicate",
  label (.input "tracker_remove_duplicate_with_replacement" "target") "Issue proposed as canonical",
  { subject := .input "tracker_remove_duplicate_with_replacement" "expected_revision"
    label := "Last known revision of the historical duplicate relation"
    unit := some "revisions" },
  { subject := .input "tracker_remove_duplicate_with_replacement" "state"
    label := "Active workflow restored to the issue" },
  { subject := .input "tracker_remove_duplicate_with_replacement" "workflow_revision"
    label := "Checked team workflow revision"
    unit := some "revisions" },
  { subject := .command "tracker_remove_duplicate_with_default"
    purpose := "Remove the duplicate and restore the earlier category's effective default." },
  label (.input "tracker_remove_duplicate_with_default" "node") "Issue proposed as a duplicate",
  label (.input "tracker_remove_duplicate_with_default" "target") "Issue proposed as canonical",
  { subject := .input "tracker_remove_duplicate_with_default" "expected_revision"
    label := "Last known revision of the historical duplicate relation"
    unit := some "revisions" },
  { subject := .input "tracker_remove_duplicate_with_default" "state"
    label := "Active workflow restored to the issue" },
  { subject := .input "tracker_remove_duplicate_with_default" "workflow_revision"
    label := "Checked team workflow revision"
    unit := some "revisions" },
  label (.field "tracker_duplicate_relation_receipt" "item") "Source issue for this change",
  { subject := .field "tracker_duplicate_relation_receipt" "data"
    label := "Original relation request and checked inputs" },
  { subject := .command "tracker_record_duplicate_relation_receipt"
    purpose := "Keep the original checked inputs for exact retries of a duplicate change." },
  label (.input "tracker_record_duplicate_relation_receipt" "item") "Source issue for this change",
  { subject := .input "tracker_record_duplicate_relation_receipt" "data"
    label := "Original relation request and checked inputs" }]

end Duplicates

end Curvier
