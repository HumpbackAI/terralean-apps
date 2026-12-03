import Tracker.Duplicates

/-!
# Duplicate notes, engagement counts and team keys

The duplicate commands that also record a note, resolving a duplicate together with its
workflow state, the counts behind engagement filters, and renaming a team key while keeping
its history.
-/

open Memex Memex.KernelApp Memex.KernelAppStd Memex.DerivedTypes

namespace Curvier

/-! Expressions and checks that several commands share. -/

def duplicateWorkflowCanonicalChanged : Check :=
  check "duplicate_workflow_canonical_changed"
    "Use the current canonical issue for this transition."
    (eq (f "s.duplicate_canonical") (f "u.id"))

def duplicateWorkflowRequestedStateInvalid : Check :=
  check "duplicate_workflow_requested_state_invalid"
    "Choose an active ordinary state in the source issue's team."
    duplicateWorkflowRestoreStateValid

def duplicateWorkflowRequestedStateArchiving : Check :=
  check "duplicate_workflow_requested_state_archiving"
    "Choose a workflow state that has no pending archive."
    (neg (isSet (f "w.archive_pending")))

def duplicateWorkflowStatusRequiresTeamless : Check :=
  check "duplicate_workflow_status_requires_teamless"
    "Choose a workflow state when the issue has a team."
    (neg (isSet (f "s.team")))

def duplicateWorkflowEmptyStatus : Check :=
  check "duplicate_workflow_empty_status" "Enter a status." (fieldIsNot "input.status" "")

def teamKeyActiveWorkspace : Expr := both (neg (f "t.deleted")) (eq (f "t.root") (f "r.id"))

def teamKeyUnavailableTeam : Check :=
  check "team_key_unavailable_team" "Choose an active team in this workspace."
    teamKeyActiveWorkspace

def teamKeyBlank : Check := check "team_key_blank" "Enter a team key." (fieldIsNot "input.key" "")

def teamKeyUnchanged : Check :=
  check "team_key_unchanged" "Choose a different team key." (neg (eq (f "t.key") (f "input.key")))

def teamKeyInitialRevision : Expr :=
  both (neg (isSet (f "t.key_revision"))) (eq (f "input.expected_revision") (int 1))

def teamKeyMatchesRevision : Expr :=
  either (eq (f "t.key_revision") (f "input.expected_revision")) teamKeyInitialRevision

def teamKeyRevision : Check :=
  check "team_key_revision" "Reload the team and confirm its current key." teamKeyMatchesRevision

def teamKeyMatchesReservation : Expr :=
  both (eq (f "a.team") (f "t.id")) (eq (f "a.key") (f "input.key"))

namespace DuplicateWorkflow

/-! ## Record types -/

def trackerTeamKeyRename : RecordType where
  id := "tracker_team_key_rename"
  fields := [ref "team" "tracker_team", ref "reservation" "tracker_team_alias",
    fld "previous_key" .str true, fld "key" .str true, fld "revision" .int true,
    fld "actor_id" .uuid true, fld "occurred_at" .timestamp true,
    fld "created_reservation" .bool true]
  uniques := [["team", "revision"]]

def types : List RecordType := [trackerTeamKeyRename]

/-! ## Counts -/

def rollups : List RelationRollup := [
  rollup "tracker_item_live_comment_count" "tracker_item" "live_comment_count" "tracker_comment"
    "item" .count
    (filter := some (neg (f "deleted"))),
  rollup "tracker_item_live_reply_count" "tracker_item" "live_reply_count" "tracker_comment" "item"
    .count
    (filter := some (both (neg (f "deleted")) (isSet (f "parent_id")))),
  rollup "tracker_item_active_incoming_relation_count" "tracker_item"
    "active_incoming_relation_count" "tracker_issue_relation" "target" .count
    (filter := some (f "active")),
  rollup "tracker_item_active_outgoing_relation_count" "tracker_item"
    "active_outgoing_relation_count" "tracker_issue_relation" "source" .count
    (filter := some (f "active")),
  rollup "tracker_root_discussed_issue_count" "tracker_root" "discussed_issue_count" "tracker_item"
    "root" .count
    (filter := some (both (fieldIs "kind" "issue")
        (both (neg (f "deleted")) (lt (int 0) (f "live_comment_count")))))]

/-! ## Commands -/

def trackerCreateDuplicatePathWithNote : Command where
  name := "tracker_create_duplicate_path_with_note"
  roles := ["owner"]
  params := [refParam "proof" "tracker_duplicate_path_check",
    refParam "state" "tracker_state" false, param "note" .text]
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
    .create "change_note" "tracker_relation_change_note" [("root", f "s.root"),
      ("body", f "input.note")],
    .create "r" "tracker_issue_relation" [("root", f "g.root"), ("source", f "s.id"),
      ("target", f "u.id"), ("source_key", f "s.position"), ("target_key", f "u.position"),
      ("kind", str "duplicate"), ("active", .lit (.bool true)), ("revision", int 1),
      ("created_by", f "actor"), ("created_at", f "now"), ("updated_at", f "now"),
      ("change_note", f "change_note.id")],
    .update "n" [("parent", f "t.id"), ("active_link", f "r.id"), ("previous_state", f "s.state"),
      ("previous_status", f "s.status"), ("duplicate_state", f "w.id")],
    .update "g" [("revision", plus "g.revision" (int 1))], .update "p" [("phase", str "accepted")],
    .update "s" [("status", str "canceled"), ("state", f "w.id"), ("updated_at", f "now"),
      ("duplicate_canonical", f "u.id")]]

def trackerRestoreDuplicatePathWithNote : Command where
  name := "tracker_restore_duplicate_path_with_note"
  roles := ["owner"]
  params := [refParam "proof" "tracker_duplicate_path_check",
    refParam "state" "tracker_state" false, param "note" .text]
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
    .create "change_note" "tracker_relation_change_note" [("root", f "s.root"),
      ("body", f "input.note")],
    .update "r" [("active", .lit (.bool true)), ("updated_at", f "now"),
      ("revision", plus "r.revision" (int 1)), ("change_note", f "change_note.id")],
    .update "n" [("parent", f "t.id"), ("active_link", f "r.id"), ("previous_state", f "s.state"),
      ("previous_status", f "s.status"), ("duplicate_state", f "w.id")],
    .update "g" [("revision", plus "g.revision" (int 1))], .update "p" [("phase", str "accepted")],
    .update "s" [("status", str "canceled"), ("state", f "w.id"), ("updated_at", f "now"),
      ("duplicate_canonical", f "u.id")]]

def trackerRemoveDuplicatePathWithNote : Command where
  name := "tracker_remove_duplicate_path_with_note"
  roles := ["owner"]
  params := [refParam "node" "tracker_duplicate_path_node",
    refParam "target" "tracker_duplicate_path_node", param "expected_revision" .int,
    refParam "state" "tracker_state" false, param "note" .text]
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
    .create "change_note" "tracker_relation_change_note" [("root", f "s.root"),
      ("body", f "input.note")],
    .update "r" [("active", .lit (.bool false)), ("updated_at", f "now"),
      ("revision", plus "r.revision" (int 1)), ("change_note", f "change_note.id")],
    .update "n" [("parent", .lit .none), ("active_link", .lit .none),
      ("previous_state", .lit .none), ("previous_status", .lit .none),
      ("duplicate_state", .lit .none)],
    .update "g" [("revision", plus "g.revision" (int 1))],
    .update "s" [("updated_at", f "now"), ("state", f "w.id"), ("status", f "w.status"),
      ("duplicate_canonical", .lit .none)]]

def trackerRemoveDuplicatePathTeamlessWithNote : Command where
  name := "tracker_remove_duplicate_path_teamless_with_note"
  roles := ["owner"]
  params := [refParam "node" "tracker_duplicate_path_node",
    refParam "target" "tracker_duplicate_path_node", param "expected_revision" .int,
    param "note" .text]
  bindings := [bindInput "n" "tracker_duplicate_path_node" "node",
    bindField "g" "tracker_duplicate_graph" "n" "graph", bindField "s" "tracker_item" "n" "item",
    bindInput "t" "tracker_duplicate_path_node" "target", bindField "u" "tracker_item" "t" "item",
    bindField "r" "tracker_issue_relation" "n" "active_link"]
  checks := [duplicateRelationKind, duplicateRelationSource, duplicateRelationTarget,
    duplicateRelationRevision, duplicatePathWrongTarget, duplicateLinkInactive,
    duplicateWorkflowRestoreTeamless]
  effects := [
    .create "change_note" "tracker_relation_change_note" [("root", f "s.root"),
      ("body", f "input.note")],
    .update "r" [("active", .lit (.bool false)), ("updated_at", f "now"),
      ("revision", plus "r.revision" (int 1)), ("change_note", f "change_note.id")],
    .update "n" [("parent", .lit .none), ("active_link", .lit .none),
      ("previous_state", .lit .none), ("previous_status", .lit .none),
      ("duplicate_state", .lit .none)],
    .update "g" [("revision", plus "g.revision" (int 1))],
    .update "s" [("updated_at", f "now"), ("status", f "n.previous_status"),
      ("duplicate_canonical", .lit .none)]]

def trackerRemoveDuplicatePathKeepStateWithNote : Command where
  name := "tracker_remove_duplicate_path_keep_state_with_note"
  roles := ["owner"]
  params := [refParam "node" "tracker_duplicate_path_node",
    refParam "target" "tracker_duplicate_path_node", param "expected_revision" .int,
    param "note" .text]
  bindings := [bindInput "n" "tracker_duplicate_path_node" "node",
    bindField "g" "tracker_duplicate_graph" "n" "graph", bindField "s" "tracker_item" "n" "item",
    bindInput "t" "tracker_duplicate_path_node" "target", bindField "u" "tracker_item" "t" "item",
    bindField "r" "tracker_issue_relation" "n" "active_link"]
  checks := [duplicateRelationKind, duplicateRelationSource, duplicateRelationTarget,
    duplicateRelationRevision, duplicatePathWrongTarget, duplicateLinkInactive,
    duplicateWorkflowStillMarked]
  effects := [
    .create "change_note" "tracker_relation_change_note" [("root", f "s.root"),
      ("body", f "input.note")],
    .update "r" [("active", .lit (.bool false)), ("updated_at", f "now"),
      ("revision", plus "r.revision" (int 1)), ("change_note", f "change_note.id")],
    .update "n" [("parent", .lit .none), ("active_link", .lit .none),
      ("previous_state", .lit .none), ("previous_status", .lit .none),
      ("duplicate_state", .lit .none)],
    .update "g" [("revision", plus "g.revision" (int 1))],
    .update "s" [("updated_at", f "now"), ("duplicate_canonical", .lit .none)]]

def trackerRemoveDuplicateWithReplacementWithNote : Command where
  name := "tracker_remove_duplicate_with_replacement_with_note"
  roles := ["owner"]
  params := [refParam "node" "tracker_duplicate_path_node",
    refParam "target" "tracker_duplicate_path_node", param "expected_revision" .int,
    refParam "state" "tracker_state" false, param "workflow_revision" .int, param "note" .text]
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
    .create "change_note" "tracker_relation_change_note" [("root", f "s.root"),
      ("body", f "input.note")],
    .update "r" [("active", .lit (.bool false)), ("updated_at", f "now"),
      ("revision", plus "r.revision" (int 1)), ("change_note", f "change_note.id")],
    .update "n" [("parent", .lit .none), ("active_link", .lit .none),
      ("previous_state", .lit .none), ("previous_status", .lit .none),
      ("duplicate_state", .lit .none)],
    .update "g" [("revision", plus "g.revision" (int 1))],
    .update "s" [("updated_at", f "now"), ("state", f "w.id"), ("status", f "w.status"),
      ("duplicate_canonical", .lit .none)]]

def trackerRemoveDuplicateWithDefaultWithNote : Command where
  name := "tracker_remove_duplicate_with_default_with_note"
  roles := ["owner"]
  params := [refParam "node" "tracker_duplicate_path_node",
    refParam "target" "tracker_duplicate_path_node", param "expected_revision" .int,
    refParam "state" "tracker_state" false, param "workflow_revision" .int, param "note" .text]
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
    .create "change_note" "tracker_relation_change_note" [("root", f "s.root"),
      ("body", f "input.note")],
    .update "r" [("active", .lit (.bool false)), ("updated_at", f "now"),
      ("revision", plus "r.revision" (int 1)), ("change_note", f "change_note.id")],
    .update "n" [("parent", .lit .none), ("active_link", .lit .none),
      ("previous_state", .lit .none), ("previous_status", .lit .none),
      ("duplicate_state", .lit .none)],
    .update "g" [("revision", plus "g.revision" (int 1))],
    .update "s" [("updated_at", f "now"), ("state", f "w.id"), ("status", f "w.status"),
      ("duplicate_canonical", .lit .none)]]

def trackerResolveDuplicateWorkflow : Command where
  name := "tracker_resolve_duplicate_workflow"
  roles := ["owner"]
  params := [refParam "node" "tracker_duplicate_path_node",
    refParam "target" "tracker_duplicate_path_node", param "expected_revision" .int,
    refParam "state" "tracker_state"]
  bindings := [bindInput "n" "tracker_duplicate_path_node" "node",
    bindField "g" "tracker_duplicate_graph" "n" "graph", bindField "s" "tracker_item" "n" "item",
    bindInput "t" "tracker_duplicate_path_node" "target", bindField "u" "tracker_item" "t" "item",
    bindField "r" "tracker_issue_relation" "n" "active_link", bindInput "w" "tracker_state" "state"]
  checks := [duplicateRelationKind, duplicateRelationSource, duplicateRelationTarget,
    duplicateRelationRevision, duplicatePathWrongTarget, duplicateLinkInactive,
    duplicateWorkflowCanonicalChanged, duplicateWorkflowRequestedStateInvalid,
    duplicateWorkflowRequestedStateArchiving]
  effects := [
    .update "r" [("active", .lit (.bool false)), ("updated_at", f "now"),
      ("revision", plus "r.revision" (int 1))],
    .update "n" [("parent", .lit .none), ("active_link", .lit .none),
      ("previous_state", .lit .none), ("previous_status", .lit .none),
      ("duplicate_state", .lit .none)],
    .update "g" [("revision", plus "g.revision" (int 1))],
    .update "s" [("updated_at", f "now"), ("state", f "w.id"), ("status", f "w.status"),
      ("duplicate_canonical", .lit .none)]]

def trackerResolveDuplicateWorkflowTeamless : Command where
  name := "tracker_resolve_duplicate_workflow_teamless"
  roles := ["owner"]
  params := [refParam "node" "tracker_duplicate_path_node",
    refParam "target" "tracker_duplicate_path_node", param "expected_revision" .int,
    param "status" .str]
  bindings := [bindInput "n" "tracker_duplicate_path_node" "node",
    bindField "g" "tracker_duplicate_graph" "n" "graph", bindField "s" "tracker_item" "n" "item",
    bindInput "t" "tracker_duplicate_path_node" "target", bindField "u" "tracker_item" "t" "item",
    bindField "r" "tracker_issue_relation" "n" "active_link"]
  checks := [duplicateRelationKind, duplicateRelationSource, duplicateRelationTarget,
    duplicateRelationRevision, duplicatePathWrongTarget, duplicateLinkInactive,
    duplicateWorkflowCanonicalChanged, duplicateWorkflowStatusRequiresTeamless,
    duplicateWorkflowEmptyStatus]
  effects := [
    .update "r" [("active", .lit (.bool false)), ("updated_at", f "now"),
      ("revision", plus "r.revision" (int 1))],
    .update "n" [("parent", .lit .none), ("active_link", .lit .none),
      ("previous_state", .lit .none), ("previous_status", .lit .none),
      ("duplicate_state", .lit .none)],
    .update "g" [("revision", plus "g.revision" (int 1))],
    .update "s" [("updated_at", f "now"), ("status", f "input.status"),
      ("duplicate_canonical", .lit .none)]]

def trackerResolveDuplicateWorkflowWithNote : Command where
  name := "tracker_resolve_duplicate_workflow_with_note"
  roles := ["owner"]
  params := [refParam "node" "tracker_duplicate_path_node",
    refParam "target" "tracker_duplicate_path_node", param "expected_revision" .int,
    refParam "state" "tracker_state", param "note" .text]
  bindings := [bindInput "n" "tracker_duplicate_path_node" "node",
    bindField "g" "tracker_duplicate_graph" "n" "graph", bindField "s" "tracker_item" "n" "item",
    bindInput "t" "tracker_duplicate_path_node" "target", bindField "u" "tracker_item" "t" "item",
    bindField "r" "tracker_issue_relation" "n" "active_link", bindInput "w" "tracker_state" "state"]
  checks := [duplicateRelationKind, duplicateRelationSource, duplicateRelationTarget,
    duplicateRelationRevision, duplicatePathWrongTarget, duplicateLinkInactive,
    duplicateWorkflowCanonicalChanged, duplicateWorkflowRequestedStateInvalid,
    duplicateWorkflowRequestedStateArchiving]
  effects := [
    .create "change_note" "tracker_relation_change_note" [("root", f "s.root"),
      ("body", f "input.note")],
    .update "r" [("active", .lit (.bool false)), ("updated_at", f "now"),
      ("revision", plus "r.revision" (int 1)), ("change_note", f "change_note.id")],
    .update "n" [("parent", .lit .none), ("active_link", .lit .none),
      ("previous_state", .lit .none), ("previous_status", .lit .none),
      ("duplicate_state", .lit .none)],
    .update "g" [("revision", plus "g.revision" (int 1))],
    .update "s" [("updated_at", f "now"), ("state", f "w.id"), ("status", f "w.status"),
      ("duplicate_canonical", .lit .none)]]

def trackerResolveDuplicateWorkflowTeamlessWithNote : Command where
  name := "tracker_resolve_duplicate_workflow_teamless_with_note"
  roles := ["owner"]
  params := [refParam "node" "tracker_duplicate_path_node",
    refParam "target" "tracker_duplicate_path_node", param "expected_revision" .int,
    param "status" .str, param "note" .text]
  bindings := [bindInput "n" "tracker_duplicate_path_node" "node",
    bindField "g" "tracker_duplicate_graph" "n" "graph", bindField "s" "tracker_item" "n" "item",
    bindInput "t" "tracker_duplicate_path_node" "target", bindField "u" "tracker_item" "t" "item",
    bindField "r" "tracker_issue_relation" "n" "active_link"]
  checks := [duplicateRelationKind, duplicateRelationSource, duplicateRelationTarget,
    duplicateRelationRevision, duplicatePathWrongTarget, duplicateLinkInactive,
    duplicateWorkflowCanonicalChanged, duplicateWorkflowStatusRequiresTeamless,
    duplicateWorkflowEmptyStatus]
  effects := [
    .create "change_note" "tracker_relation_change_note" [("root", f "s.root"),
      ("body", f "input.note")],
    .update "r" [("active", .lit (.bool false)), ("updated_at", f "now"),
      ("revision", plus "r.revision" (int 1)), ("change_note", f "change_note.id")],
    .update "n" [("parent", .lit .none), ("active_link", .lit .none),
      ("previous_state", .lit .none), ("previous_status", .lit .none),
      ("duplicate_state", .lit .none)],
    .update "g" [("revision", plus "g.revision" (int 1))],
    .update "s" [("updated_at", f "now"), ("status", f "input.status"),
      ("duplicate_canonical", .lit .none)]]

def trackerRenameTeamKey : Command where
  name := "tracker_rename_team_key"
  roles := ["owner", "admin"]
  params := [refParam "root" "tracker_root", refParam "team" "tracker_team", param "key" .str,
    param "expected_revision" .int]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "t" "tracker_team" "team"]
  checks := [teamKeyUnavailableTeam, teamKeyBlank, teamKeyUnchanged, teamKeyRevision]
  effects := [.create "a" "tracker_team_alias" [("team", f "t.id"), ("key", f "input.key")],
    .update "t" [("key", f "input.key"), ("key_revision", plus "input.expected_revision" (int 1))],
    .create "event" "tracker_team_key_rename" [("team", f "t.id"), ("reservation", f "a.id"),
      ("previous_key", f "t.key"), ("key", f "input.key"),
      ("revision", plus "input.expected_revision" (int 1)), ("actor_id", f "actor"),
      ("occurred_at", f "now"), ("created_reservation", .lit (.bool true))]]

def trackerRestoreTeamKey : Command where
  name := "tracker_restore_team_key"
  roles := ["owner", "admin"]
  params := [refParam "root" "tracker_root", refParam "team" "tracker_team", param "key" .str,
    param "expected_revision" .int, refParam "reservation" "tracker_team_alias"]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "t" "tracker_team" "team",
    bindInput "a" "tracker_team_alias" "reservation"]
  checks := [teamKeyUnavailableTeam, teamKeyBlank, teamKeyUnchanged, teamKeyRevision,
    check "team_key_foreign_reservation" "Choose an unused key or one reserved by this team."
      teamKeyMatchesReservation]
  effects := [
    .update "t" [("key", f "input.key"), ("key_revision", plus "input.expected_revision" (int 1))],
    .create "event" "tracker_team_key_rename" [("team", f "t.id"), ("reservation", f "a.id"),
      ("previous_key", f "t.key"), ("key", f "input.key"),
      ("revision", plus "input.expected_revision" (int 1)), ("actor_id", f "actor"),
      ("occurred_at", f "now"), ("created_reservation", .lit (.bool false))]]

def commands : List Command := [
  trackerCreateDuplicatePathWithNote, trackerRestoreDuplicatePathWithNote,
  trackerRemoveDuplicatePathWithNote, trackerRemoveDuplicatePathTeamlessWithNote,
  trackerRemoveDuplicatePathKeepStateWithNote, trackerRemoveDuplicateWithReplacementWithNote,
  trackerRemoveDuplicateWithDefaultWithNote, trackerResolveDuplicateWorkflow,
  trackerResolveDuplicateWorkflowTeamless, trackerResolveDuplicateWorkflowWithNote,
  trackerResolveDuplicateWorkflowTeamlessWithNote, trackerRenameTeamKey, trackerRestoreTeamKey]

/-! ## Views -/

def trackerTeamKeyHistoryView : View where
  name := "tracker_team_key_history"
  root := "tracker_team"
  member := "tracker_team_key_rename"
  relation := "team"
  reason := str "team key rename"
  sort := [{ field := "revision", descending := true }]

def views : List View := [trackerTeamKeyHistoryView]

/-! ## Conditions -/

def conditions : List Condition := [
  { id := "team_key_active_workspace"
    meaning := "The rename stays within an active team in the tracker."
    holds := .expr teamKeyActiveWorkspace
    examples := [
        { env := [("t.deleted", .bool false), ("t.root", .str "r"), ("r.id", .str "r")]
          holds := true },
        { env := [("t.deleted", .bool true), ("t.root", .str "r"), ("r.id", .str "r")]
          holds := false }]
    question := "Can this team be renamed?" },
  { id := "team_key_has_text"
    meaning := "A reservation needs a key."
    holds := .expr (fieldIsNot "input.key" "")
    examples := [{ env := [("input.key", .str "NEW")], holds := true },
        { env := [("input.key", .str "")], holds := false }]
    question := "Did the caller supply a key?" },
  { id := "team_key_differs"
    meaning := "Renaming changes the current team key."
    holds := .expr (neg (eq (f "t.key") (f "input.key")))
    examples := [{ env := [("t.key", .str "OLD"), ("input.key", .str "NEW")], holds := true },
        { env := [("t.key", .str "OLD"), ("input.key", .str "OLD")], holds := false }]
    question := "Is the new key different?" },
  { id := "team_key_never_renamed"
    meaning := "An existing team begins at the initial key revision."
    holds := .expr (neg (isSet (f "t.key_revision")))
    examples := [{ env := [], holds := true },
        { env := [("t.key_revision", .int 2)], holds := false }]
    question := "Is this the first rename?" },
  { id := "team_key_initial_revision"
    meaning := "The first rename starts from the initial revision."
    holds := .expr teamKeyInitialRevision
    examples := [{ env := [("input.expected_revision", .int 1)], holds := true },
        { env := [("input.expected_revision", .int 2)], holds := false }]
    question := "Did the caller see the initial key?" },
  { id := "team_key_matches_revision"
    meaning := "The caller has seen the last rename."
    holds := .expr teamKeyMatchesRevision
    examples := [
        { env := [("t.key_revision", .int 1), ("input.expected_revision", .int 1)], holds := true },
        { env := [("t.key_revision", .int 2), ("input.expected_revision", .int 1)], holds := false }]
    question := "Is the team key revision current?" },
  { id := "team_key_matches_reservation"
    meaning := "The reservation belongs to the team and names the requested key."
    holds := .expr teamKeyMatchesReservation
    examples := [
        { env := [("t.id", .str "t"), ("a.team", .str "t"), ("input.key", .str "OLD"),
              ("a.key", .str "OLD")]
          holds := true },
        { env := [("t.id", .str "t"), ("a.team", .str "other"), ("input.key", .str "OLD"),
              ("a.key", .str "OLD")]
          holds := false }]
    question := "Can the team reuse this key?" }]

/-! ## Labels and purposes -/

def notes : List Note := [
  { subject := .command "tracker_create_duplicate_path_with_note"
    purpose := "Save a checked canonical duplicate link." },
  label (.input "tracker_create_duplicate_path_with_note" "proof") "Current duplicate path check",
  { subject := .input "tracker_create_duplicate_path_with_note" "state"
    label := "Team workflow state after this change" },
  { subject := .input "tracker_create_duplicate_path_with_note" "note"
    label := "Note retained in relation history" },
  { subject := .command "tracker_restore_duplicate_path_with_note"
    purpose := "Restore a checked canonical duplicate link." },
  label (.input "tracker_restore_duplicate_path_with_note" "proof") "Current duplicate path check",
  { subject := .input "tracker_restore_duplicate_path_with_note" "state"
    label := "Team workflow state after this change" },
  { subject := .input "tracker_restore_duplicate_path_with_note" "note"
    label := "Note retained in relation history" },
  { subject := .command "tracker_remove_duplicate_path_with_note"
    purpose := "Remove a canonical link and retain the original relation." },
  label (.input "tracker_remove_duplicate_path_with_note" "node") "Issue proposed as a duplicate",
  label (.input "tracker_remove_duplicate_path_with_note" "target") "Issue proposed as canonical",
  { subject := .input "tracker_remove_duplicate_path_with_note" "expected_revision"
    label := "Last known revision of the historical duplicate relation"
    unit := some "revisions" },
  { subject := .input "tracker_remove_duplicate_path_with_note" "state"
    label := "Team workflow state after this change" },
  { subject := .input "tracker_remove_duplicate_path_with_note" "note"
    label := "Note retained in relation history" },
  { subject := .command "tracker_remove_duplicate_path_teamless_with_note"
    purpose := "Remove the link and restore the earlier teamless status." },
  { subject := .input "tracker_remove_duplicate_path_teamless_with_note" "node"
    label := "Issue proposed as a duplicate" },
  { subject := .input "tracker_remove_duplicate_path_teamless_with_note" "target"
    label := "Issue proposed as canonical" },
  { subject := .input "tracker_remove_duplicate_path_teamless_with_note" "expected_revision"
    label := "Last known revision of the historical duplicate relation"
    unit := some "revisions" },
  { subject := .input "tracker_remove_duplicate_path_teamless_with_note" "note"
    label := "Note retained in relation history" },
  { subject := .command "tracker_remove_duplicate_path_keep_state_with_note"
    purpose := "Remove an obsolete link and preserve the newer workflow state." },
  { subject := .input "tracker_remove_duplicate_path_keep_state_with_note" "node"
    label := "Issue proposed as a duplicate" },
  { subject := .input "tracker_remove_duplicate_path_keep_state_with_note" "target"
    label := "Issue proposed as canonical" },
  { subject := .input "tracker_remove_duplicate_path_keep_state_with_note" "expected_revision"
    label := "Last known revision of the historical duplicate relation"
    unit := some "revisions" },
  { subject := .input "tracker_remove_duplicate_path_keep_state_with_note" "note"
    label := "Note retained in relation history" },
  { subject := .command "tracker_remove_duplicate_with_replacement_with_note"
    purpose := "Remove the duplicate and restore the earlier state's active replacement." },
  { subject := .input "tracker_remove_duplicate_with_replacement_with_note" "node"
    label := "Issue proposed as a duplicate" },
  { subject := .input "tracker_remove_duplicate_with_replacement_with_note" "target"
    label := "Issue proposed as canonical" },
  { subject := .input "tracker_remove_duplicate_with_replacement_with_note" "expected_revision"
    label := "Last known revision of the historical duplicate relation"
    unit := some "revisions" },
  { subject := .input "tracker_remove_duplicate_with_replacement_with_note" "state"
    label := "Active workflow restored to the issue" },
  { subject := .input "tracker_remove_duplicate_with_replacement_with_note" "workflow_revision"
    label := "Checked team workflow revision"
    unit := some "revisions" },
  { subject := .input "tracker_remove_duplicate_with_replacement_with_note" "note"
    label := "Note retained in relation history" },
  { subject := .command "tracker_remove_duplicate_with_default_with_note"
    purpose := "Remove the duplicate and restore the earlier category's effective default." },
  { subject := .input "tracker_remove_duplicate_with_default_with_note" "node"
    label := "Issue proposed as a duplicate" },
  { subject := .input "tracker_remove_duplicate_with_default_with_note" "target"
    label := "Issue proposed as canonical" },
  { subject := .input "tracker_remove_duplicate_with_default_with_note" "expected_revision"
    label := "Last known revision of the historical duplicate relation"
    unit := some "revisions" },
  { subject := .input "tracker_remove_duplicate_with_default_with_note" "state"
    label := "Active workflow restored to the issue" },
  { subject := .input "tracker_remove_duplicate_with_default_with_note" "workflow_revision"
    label := "Checked team workflow revision"
    unit := some "revisions" },
  { subject := .input "tracker_remove_duplicate_with_default_with_note" "note"
    label := "Note retained in relation history" },
  { subject := .command "tracker_resolve_duplicate_workflow"
    purpose := "Change the issue workflow and retire its canonical relation in one transaction." },
  label (.input "tracker_resolve_duplicate_workflow" "node") "Issue proposed as a duplicate",
  label (.input "tracker_resolve_duplicate_workflow" "target") "Issue proposed as canonical",
  { subject := .input "tracker_resolve_duplicate_workflow" "expected_revision"
    label := "Last known revision of the historical duplicate relation"
    unit := some "revisions" },
  label (.input "tracker_resolve_duplicate_workflow" "state") "Requested ordinary workflow state",
  { subject := .command "tracker_resolve_duplicate_workflow_teamless"
    purpose := "Change the issue workflow and retire its canonical relation in one transaction." },
  { subject := .input "tracker_resolve_duplicate_workflow_teamless" "node"
    label := "Issue proposed as a duplicate" },
  { subject := .input "tracker_resolve_duplicate_workflow_teamless" "target"
    label := "Issue proposed as canonical" },
  { subject := .input "tracker_resolve_duplicate_workflow_teamless" "expected_revision"
    label := "Last known revision of the historical duplicate relation"
    unit := some "revisions" },
  { subject := .input "tracker_resolve_duplicate_workflow_teamless" "status"
    label := "Requested status for the teamless issue" },
  { subject := .command "tracker_resolve_duplicate_workflow_with_note"
    purpose := "Change the issue workflow and retire its canonical relation in one transaction." },
  { subject := .input "tracker_resolve_duplicate_workflow_with_note" "node"
    label := "Issue proposed as a duplicate" },
  { subject := .input "tracker_resolve_duplicate_workflow_with_note" "target"
    label := "Issue proposed as canonical" },
  { subject := .input "tracker_resolve_duplicate_workflow_with_note" "expected_revision"
    label := "Last known revision of the historical duplicate relation"
    unit := some "revisions" },
  { subject := .input "tracker_resolve_duplicate_workflow_with_note" "state"
    label := "Requested ordinary workflow state" },
  { subject := .input "tracker_resolve_duplicate_workflow_with_note" "note"
    label := "Note retained in relation history" },
  { subject := .command "tracker_resolve_duplicate_workflow_teamless_with_note"
    purpose := "Change the issue workflow and retire its canonical relation in one transaction." },
  { subject := .input "tracker_resolve_duplicate_workflow_teamless_with_note" "node"
    label := "Issue proposed as a duplicate" },
  { subject := .input "tracker_resolve_duplicate_workflow_teamless_with_note" "target"
    label := "Issue proposed as canonical" },
  { subject := .input "tracker_resolve_duplicate_workflow_teamless_with_note" "expected_revision"
    label := "Last known revision of the historical duplicate relation"
    unit := some "revisions" },
  { subject := .input "tracker_resolve_duplicate_workflow_teamless_with_note" "status"
    label := "Requested status for the teamless issue" },
  { subject := .input "tracker_resolve_duplicate_workflow_teamless_with_note" "note"
    label := "Note retained in relation history" },
  { subject := .field "tracker_item" "duplicate_canonical"
    label := "Canonical issue of the current duplicate relation" },
  label (.field "tracker_item" "live_comment_count") "Live comments and replies" "comments",
  { subject := .total "tracker_item" "live_comment_count"
    purpose := "Maintain the current count of Live comments and replies." },
  label (.field "tracker_item" "live_reply_count") "Live replies" "replies",
  purpose (.total "tracker_item" "live_reply_count") "Maintain the current count of Live replies.",
  { subject := .field "tracker_item" "active_incoming_relation_count"
    label := "Active relations pointing to this item"
    unit := some "relations" },
  { subject := .total "tracker_item" "active_incoming_relation_count"
    purpose := "Maintain the current count of Active relations pointing to this item." },
  { subject := .field "tracker_item" "active_outgoing_relation_count"
    label := "Active relations from this item"
    unit := some "relations" },
  { subject := .total "tracker_item" "active_outgoing_relation_count"
    purpose := "Maintain the current count of Active relations from this item." },
  label (.field "tracker_root" "discussed_issue_count") "Active issues with discussion" "issues",
  { subject := .total "tracker_root" "discussed_issue_count"
    purpose := "Maintain the current count of Active issues with discussion." },
  label (.field "tracker_team" "key_revision") "Team key revision" "revisions",
  label (.field "tracker_team_key_rename" "team") "Renamed team",
  label (.field "tracker_team_key_rename" "reservation") "Permanent key reservation",
  label (.field "tracker_team_key_rename" "previous_key") "Prior key",
  label (.field "tracker_team_key_rename" "key") "New key",
  label (.field "tracker_team_key_rename" "revision") "Saved key revision" "revisions",
  label (.field "tracker_team_key_rename" "actor_id") "Person who renamed the team",
  label (.field "tracker_team_key_rename" "occurred_at") "When the team key changed" "microseconds",
  label (.field "tracker_team_key_rename" "created_reservation") "This rename reserved the key",
  purpose (.view "tracker_team_key_history") "Read the team's recorded key changes.",
  { subject := .command "tracker_rename_team_key"
    purpose := "Change the team key and retain the historical reservation." },
  label (.input "tracker_rename_team_key" "root") "Tracker workspace",
  label (.input "tracker_rename_team_key" "team") "Team to rename",
  label (.input "tracker_rename_team_key" "key") "Requested team key",
  label (.input "tracker_rename_team_key" "expected_revision") "Seen key revision" "revisions",
  { subject := .command "tracker_restore_team_key"
    purpose := "Change the team key and retain the historical reservation." },
  label (.input "tracker_restore_team_key" "root") "Tracker workspace",
  label (.input "tracker_restore_team_key" "team") "Team to rename",
  label (.input "tracker_restore_team_key" "key") "Requested team key",
  label (.input "tracker_restore_team_key" "expected_revision") "Seen key revision" "revisions",
  label (.input "tracker_restore_team_key" "reservation") "Existing reservation for this team"]

end DuplicateWorkflow

end Curvier
