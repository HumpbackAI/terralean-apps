import Tracker.Agents

/-!
# Parent filters and activity history

Filtering by parent issue, the activity history of templates, relations, cycle assignments
and labels, template trash, blocker removal and restoring archived issues.
-/

open Memex Memex.KernelApp Memex.KernelAppStd Memex.DerivedTypes

namespace Curvier

/-! Expressions and checks that several commands share. -/

def parentFilterTreeChanged : Check :=
  check "parent_filter_tree_changed"
    "Refresh the parent issue filter before making a checked hierarchy change."
    (eq (f "g.tick") (f "g.parent_filter_tick"))

def parentFilterLinkMismatch : Check :=
  check "parent_filter_link_mismatch" "Use the parent filter link for this issue node."
    (eq (f "q.node") (f "n.id"))

def notAnIssue : Check := check "not_an_issue" "Choose an issue node." (fieldIs "i.kind" "issue")

def relationNotBlocking : Check :=
  check "relation_not_blocking" "Choose an existing blocking relation." (fieldIs "r.kind" "blocks")

def templateRevisionConflict : Check :=
  check "template_revision_conflict" "Reload this template before changing its deletion state."
    favoriteVersionMatches

def templateRestoreStateAvailable : Expr :=
  either (neg (isSet (f "p.state"))) (both (f "s.active") (neg (f "s.system")))

def archiveIssueKind : Check :=
  check "archive_issue_kind" "Choose an issue." (fieldIs "i.kind" "issue")

def archiveIssueWorkspace : Check :=
  check "archive_issue_workspace" "Choose an issue in this workspace." (eq (f "i.root") (f "r.id"))

def archiveSourceNodeMatches : Expr :=
  either (neg (isSet (f "input.node"))) (eq (f "n.item") (f "i.id"))

def archiveCaptureNoPlacement : Expr :=
  both (neg (isSet (f "input.placement"))) (neg (isSet (f "i.parent_id")))

def archiveCapturePlacementMatches : Expr :=
  either archiveCaptureNoPlacement (eq (f "p.id") (f "i.parent_id"))

def capturedPlacementMismatch : Check :=
  check "archive_placement_mismatch" "Load the issue's original placement."
    archiveCapturePlacementMatches

def archiveWorkspace : Check :=
  check "archive_workspace" "Choose a Trash entry from this workspace." (eq (f "r.id") (f "d.root"))

def archiveStaleRevision : Check :=
  check "archive_stale_revision" "Reload Trash before restoring the issue."
    (eq (f "d.revision") (f "input.expected_revision"))

def archiveRevisionExhausted : Check :=
  check "archive_revision_exhausted" "This Trash entry cannot accept another revision."
    (lt (f "d.revision") (int 9223372036854775807))

def archiveAlreadyRestored : Check :=
  check "archive_already_restored" "Choose a currently deleted issue." (f "d.deleted")

def archiveIssueAlreadyActive : Check :=
  check "archive_issue_already_active" "Choose a currently deleted issue." (f "i.deleted")

def archiveRestoreNoPlacement : Expr :=
  both (neg (isSet (f "d.placement"))) (neg (isSet (f "i.parent_id")))

def archiveRestorePlacementMatches : Expr :=
  either archiveRestoreNoPlacement (eq (f "p.id") (f "i.parent_id"))

def restoredPlacementMismatch : Check :=
  check "archive_placement_mismatch" "Load the issue's original placement."
    archiveRestorePlacementMatches

def archivePlacementInWorkspace : Expr :=
  either (neg (isSet (f "d.placement"))) (eq (f "p.root") (f "r.id"))

def archivePlacementWorkspace : Check :=
  check "archive_placement_workspace" "Choose a placement in this workspace."
    archivePlacementInWorkspace

def archivePlacementDeleted : Check :=
  check "archive_placement_deleted" "Restore the issue's placement first." (neg (f "p.deleted"))

def archiveTeamDeleted : Check :=
  check "archive_team_deleted" "Restore the issue's team first." (neg (f "t.deleted"))

def archiveTeamInWorkspace : Expr := either (neg (isSet (f "i.team"))) (eq (f "t.root") (f "r.id"))

def archiveTeamScope : Check :=
  check "archive_team_scope" "Choose a team in this workspace." archiveTeamInWorkspace

def archiveWorkflowMatches : Expr := either (neg (isSet (f "i.state"))) (eq (f "s.team") (f "t.id"))

def archiveWorkflowScope : Check :=
  check "archive_workflow_scope" "Choose the workflow for the issue's team." archiveWorkflowMatches

def archiveStateAvailable : Expr := either (neg (isSet (f "i.state"))) (f "s.active")

def archiveStateInactive : Check :=
  check "archive_state_inactive" "Restore the issue's workflow state first." archiveStateAvailable

def archiveNodeMismatch : Check :=
  check "archive_node_mismatch" "Choose the issue's own hierarchy node."
    (eq (f "n.item") (f "i.id"))

def archiveParentAvailable : Expr := either (neg (isSet (f "n.parent"))) activeSubissueParent

def archiveParentUnavailable : Check :=
  check "archive_parent_unavailable" "Restore the issue's parent first." archiveParentAvailable

namespace History

/-! ## Record types -/

def trackerParentFilterLink : RecordType where
  id := "tracker_parent_filter_link"
  fields := [ref "node" "tracker_issue_node", ref "item" "tracker_item",
    ref "parent_item" "tracker_item" false]
  uniques := [["node"]]
  queryable := ["node", "parent_item"]

def trackerTemplateActivity : RecordType where
  id := "tracker_template_activity"
  fields := [ref "template" "tracker_issue_template", fld "revision" .int true,
    fld "occurred_at" .timestamp true]
  uniques := [["template", "revision"]]

def trackerRelationActivity : RecordType where
  id := "tracker_relation_activity"
  fields := [ref "issue" "tracker_item", ref "relation" "tracker_issue_relation",
    choice "kind" ["related", "blocks", "duplicate"],
    choice "event_type" ["created", "removed", "restored"], fld "revision" .int true,
    fld "occurred_at" .timestamp true, ref "change_note" "tracker_relation_change_note" false]
  uniques := [["issue", "relation", "revision"]]
  queryable := ["issue", "occurred_at", "revision", "relation"]

def trackerCycleAssignmentActivity : RecordType where
  id := "tracker_cycle_assignment_activity"
  fields := [ref "item" "tracker_item", ref "team" "tracker_team",
    ref "previous_cycle" "tracker_cycle" false, ref "next_cycle" "tracker_cycle" false,
    fld "occurred_at" .timestamp true]
  queryable := ["item", "team", "previous_cycle", "next_cycle", "occurred_at"]

def trackerTemplateDeletion : RecordType where
  id := "tracker_template_deletion"
  fields := [ref "root" "tracker_root", ref "template" "tracker_issue_template",
    ref "team" "tracker_team" false, fld "name" .str true, fld "title" .str true,
    fld "description" .markdown true, fld "priority" .int true, ref "state" "tracker_state" false,
    fld "object_revision" .int true, fld "object_created_at" .timestamp true,
    fld "object_updated_at" .timestamp true, fld "deleted" .bool true, fld "revision" .int true,
    fld "actor_id" .uuid true, fld "created_at" .timestamp true, fld "updated_at" .timestamp true]

def trackerLabelActivity : RecordType where
  id := "tracker_label_activity"
  fields := [ref "root" "tracker_root", ref "label" "tracker_label", fld "name" .str true,
    fld "color" .str true, fld "occurred_at" .timestamp true,
    choice "event_type" ["created", "updated", "archived"]]

def trackerArchivedIssue : RecordType where
  id := "tracker_archived_issue"
  fields := [ref "root" "tracker_root", ref "item" "tracker_item",
    ref "node" "tracker_issue_node" false, ref "placement" "tracker_item" false,
    fld "snapshot" .text true, fld "deleted" .bool true, fld "revision" .int true,
    fld "actor_id" .uuid true, fld "created_at" .timestamp true, fld "updated_at" .timestamp true,
    ref "restore_node" "tracker_issue_node" false]
  uniques := [["item"]]
  queryable := ["item"]

def types : List RecordType := [
  trackerParentFilterLink, trackerTemplateActivity, trackerRelationActivity,
  trackerCycleAssignmentActivity, trackerTemplateDeletion, trackerLabelActivity,
  trackerArchivedIssue]

/-! ## Counts -/

def rollups : List RelationRollup := [
  { id := "tracker_item_subissue_parent_node_count"
    targetType := "tracker_item"
    generation := 1
    outputField := "subissue_parent_node_count"
    sourceType := "tracker_parent_filter_link"
    sourceGeneration := 1
    relationField := "parent_item"
    operation := .count
    filter := some (eq (f "item.deleted") (.lit (.bool false)))
    hop := some { field := "item"
                  type := "tracker_item"
                  reads := ["deleted"]
                  budget := 1
                  code := "issue_node_not_unique"
                  reason := "Remove the duplicate parent filter link for this issue." } }]

/-! ## Follow-on writes -/

def followOns : List FollowOn := [
  { id := "tracker_record_template_activity"
    typeID := "tracker_issue_template"
    generation := 1
    condition := fieldIsNot "__derive_event" "delete"
    actions := [
        { id := "save_revision"
          kind := .create
          typeID := "tracker_template_activity"
          generation := 1
          fields := [{ fieldID := "template", expression := f "__derive_record" },
              { fieldID := "revision", expression := f "revision" },
              { fieldID := "occurred_at", expression := f "updated_at" }] }] },
  { id := "tracker_record_relation_activity"
    typeID := "tracker_issue_relation"
    generation := 1
    condition := either (fieldIs "__derive_event" "update")
        (both (fieldIs "__derive_event" "create") (neg (isSet (f "capture_id"))))
    actions := [
        { id := "record_source"
          kind := .create
          typeID := "tracker_relation_activity"
          generation := 1
          fields := [{ fieldID := "issue", expression := f "source" },
              { fieldID := "relation", expression := f "__derive_record" },
              { fieldID := "kind", expression := f "kind" },
              { fieldID := "revision", expression := f "revision" },
              { fieldID := "occurred_at", expression := f "updated_at" },
              { fieldID := "event_type"
                expression := .ite (fieldIs "__derive_event" "create") (str "created")
                    (.ite (f "active") (str "restored") (str "removed")) },
              { fieldID := "change_note"
                expression := .ite (eq (f "change_note") (f "__derive_old_change_note"))
                    (.lit .none)
                    (f "change_note") }] },
        { id := "record_target"
          kind := .create
          typeID := "tracker_relation_activity"
          generation := 1
          fields := [{ fieldID := "issue", expression := f "target" },
              { fieldID := "relation", expression := f "__derive_record" },
              { fieldID := "kind", expression := f "kind" },
              { fieldID := "revision", expression := f "revision" },
              { fieldID := "occurred_at", expression := f "updated_at" },
              { fieldID := "event_type"
                expression := .ite (fieldIs "__derive_event" "create") (str "created")
                    (.ite (f "active") (str "restored") (str "removed")) },
              { fieldID := "change_note"
                expression := .ite (eq (f "change_note") (f "__derive_old_change_note"))
                    (.lit .none)
                    (f "change_note") }] }] },
  { id := "tracker_record_cycle_assignment_activity"
    typeID := "tracker_cycle_assignment"
    generation := 1
    condition := both (fieldIsNot "__derive_event" "delete")
        (neg (eq (f "__derive_old_cycle") (f "cycle")))
    actions := [
        { id := "record_change"
          kind := .create
          typeID := "tracker_cycle_assignment_activity"
          generation := 1
          fields := [{ fieldID := "item", expression := f "item" },
              { fieldID := "team", expression := f "team" },
              { fieldID := "previous_cycle", expression := f "__derive_old_cycle" },
              { fieldID := "next_cycle", expression := f "cycle" },
              { fieldID := "occurred_at", expression := f "updated_at" }] }] },
  { id := "tracker_record_label_activity"
    typeID := "tracker_label"
    generation := 1
    condition := both (fieldIsNot "__derive_event" "delete")
        (neg
          (both (either (isSet (f "group_move")) (isSet (f "__derive_old_group_move")))
            (either (eq (f "group") (f "__derive_old_group"))
              (neg (either (isSet (f "group")) (isSet (f "__derive_old_group")))))))
    actions := [
        { id := "record_label_change"
          kind := .create
          typeID := "tracker_label_activity"
          generation := 1
          fields := [{ fieldID := "root", expression := f "root" },
              { fieldID := "label", expression := f "__derive_record" },
              { fieldID := "name", expression := f "name" },
              { fieldID := "color", expression := f "color" },
              { fieldID := "occurred_at", expression := f "updated_at" },
              { fieldID := "event_type"
                expression := .ite (isSet (f "archived_at")) (str "archived")
                    (.ite (fieldIs "__derive_event" "create") (str "created") (str "updated")) }] }] }]

/-! ## Commands -/

def trackerRegisterIssueNodeWithParentFilter : Command where
  name := "tracker_register_issue_node_with_parent_filter"
  params := [refParam "item" "tracker_item", refParam "tree" "tracker_issue_tree"]
  bindings := [bindInput "i" "tracker_item" "item", bindInput "g" "tracker_issue_tree" "tree"]
  checks := [notAnActiveIssue, subissueTreeMismatch, subissueTreeLoading, parentFilterTreeChanged]
  effects := [
    .create "n" "tracker_issue_node" [("item", f "i.id"), ("item_id", f "i.id"),
      ("base_revision", int 0)],
    .update "g" [("tick", plus "g.tick" (int 1)), ("parent_filter_tick", plus "g.tick" (int 1))],
    .create "projection" "tracker_parent_filter_link" [("node", f "n.id"), ("item", f "i.id"),
      ("parent_item", .lit .none)]]

def trackerAttachNewIssueNodeWithParentFilter : Command where
  name := "tracker_attach_new_issue_node_with_parent_filter"
  params := [refParam "item" "tracker_item", refParam "tree" "tracker_issue_tree",
    refParam "parent" "tracker_issue_node"]
  bindings := [bindInput "i" "tracker_item" "item", bindInput "g" "tracker_issue_tree" "tree",
    bindInput "p" "tracker_issue_node" "parent", bindField "pi" "tracker_item" "p" "item"]
  checks := [notAnActiveIssue, subissueTreeMismatch, subissueTreeLoading, invalidSubissueParent,
    subissueTrackerMismatch, parentFilterTreeChanged]
  effects := [
    .create "n" "tracker_issue_node" [("item", f "i.id"), ("item_id", f "i.id"),
      ("base_revision", int 1), ("parent", f "p.id")],
    .update "g" [("tick", plus "g.tick" (int 1)), ("parent_filter_tick", plus "g.tick" (int 1))],
    .create "projection" "tracker_parent_filter_link" [("node", f "n.id"), ("item", f "i.id"),
      ("parent_item", f "pi.id")]]

def trackerReparentIssueNodeWithParentFilter : Command where
  name := "tracker_reparent_issue_node_with_parent_filter"
  params := [refParam "node" "tracker_issue_node", refParam "tree" "tracker_issue_tree",
    refParam "parent" "tracker_issue_node", refParam "projection" "tracker_parent_filter_link"]
  bindings := [bindInput "n" "tracker_issue_node" "node", bindField "i" "tracker_item" "n" "item",
    bindInput "g" "tracker_issue_tree" "tree", bindInput "p" "tracker_issue_node" "parent",
    bindField "pi" "tracker_item" "p" "item",
    bindInput "q" "tracker_parent_filter_link" "projection"]
  checks := [notAnActiveIssue, subissueTreeMismatch, subissueTreeLoading, invalidSubissueParent,
    subissueTrackerMismatch, parentFilterTreeChanged, parentFilterLinkMismatch]
  effects := [.move "n" "parent" (f "p.id"),
    .update "g" [("tick", plus "g.tick" (int 1)), ("parent_filter_tick", plus "g.tick" (int 1))],
    .update "q" [("parent_item", f "pi.id")]]

def trackerDetachIssueNodeWithParentFilter : Command where
  name := "tracker_detach_issue_node_with_parent_filter"
  params := [refParam "node" "tracker_issue_node", refParam "tree" "tracker_issue_tree",
    refParam "projection" "tracker_parent_filter_link"]
  bindings := [bindInput "n" "tracker_issue_node" "node", bindField "i" "tracker_item" "n" "item",
    bindInput "g" "tracker_issue_tree" "tree",
    bindInput "q" "tracker_parent_filter_link" "projection"]
  checks := [notAnActiveIssue, subissueTreeMismatch, subissueTreeLoading, parentFilterTreeChanged,
    parentFilterLinkMismatch]
  effects := [.move "n" "parent" (.lit .none),
    .update "g" [("tick", plus "g.tick" (int 1)), ("parent_filter_tick", plus "g.tick" (int 1))],
    .update "q" [("parent_item", .lit .none)]]

def trackerSeedParentFilterLink : Command where
  name := "tracker_seed_parent_filter_link"
  roles := ["owner"]
  params := [refParam "node" "tracker_issue_node"]
  bindings := [bindInput "n" "tracker_issue_node" "node", bindField "i" "tracker_item" "n" "item",
    bindField "p" "tracker_issue_node" "n" "parent" (optional := true),
    bindField "pi" "tracker_item" "p" "item" (optional := true)]
  checks := [notAnIssue]
  effects := [
    .create "projection" "tracker_parent_filter_link" [("node", f "n.id"), ("item", f "i.id"),
      ("parent_item", f "pi.id")]]

def trackerSyncSubissueParent : Command where
  name := "tracker_sync_subissue_parent"
  roles := ["owner"]
  params := [refParam "projection" "tracker_parent_filter_link"]
  bindings := [bindInput "q" "tracker_parent_filter_link" "projection",
    bindField "n" "tracker_issue_node" "q" "node", bindField "i" "tracker_item" "n" "item",
    bindField "p" "tracker_issue_node" "n" "parent" (optional := true),
    bindField "pi" "tracker_item" "p" "item" (optional := true)]
  checks := [notAnIssue]
  effects := [.update "q" [("parent_item", f "pi.id")]]

def trackerConfirmParentFilter : Command where
  name := "tracker_confirm_parent_filter"
  roles := ["owner"]
  params := [refParam "tree" "tracker_issue_tree", param "tick" .int]
  bindings := [bindInput "g" "tracker_issue_tree" "tree"]
  checks := [subissueTreeLoading,
    check "parent_filter_tree_changed"
      "Read the current hierarchy before verifying its parent counts."
      (eq (f "g.tick") (f "input.tick"))]
  effects := [.update "g" [("parent_filter_tick", f "g.tick")]]

def trackerRemoveBlockingRelation : Command where
  name := "tracker_remove_blocking_relation"
  params := [refParam "set" "tracker_issue_relation_set",
    refParam "relation" "tracker_issue_relation", param "expected_revision" .int,
    param "note" .text false]
  bindings := [bindInput "g" "tracker_issue_relation_set" "set",
    bindInput "r" "tracker_issue_relation" "relation"]
  checks := [relationsLoading, relationWorkspace, relationNotBlocking, staleRelationRevision,
    relationRemoved]
  effects := [
    .update "r" [("active", .lit (.bool false)), ("revision", plus "r.revision" (int 1)),
      ("note", f "input.note"), ("updated_at", f "now")]]

def trackerDeleteIssueTemplate : Command where
  name := "tracker_delete_issue_template"
  roles := ["owner", "admin", "member"]
  params := [refParam "root" "tracker_root", refParam "template" "tracker_issue_template",
    param "expected_revision" .int]
  bindings := [bindInput "r" "tracker_root" "root",
    bindInput "p" "tracker_issue_template" "template"]
  checks := [templateWorkspace, templateRevisionConflict, templateRevisionExhausted,
    templateDeleted]
  effects := [
    .create "d" "tracker_template_deletion" [("root", f "r.id"), ("template", f "p.id"),
      ("object_revision", f "p.revision"), ("object_created_at", f "p.created_at"),
      ("object_updated_at", f "p.updated_at"), ("deleted", .lit (.bool true)),
      ("revision", plus "p.revision" (int 1)), ("actor_id", f "actor"), ("created_at", f "now"),
      ("updated_at", f "now"), ("team", f "p.team"), ("name", f "p.name"), ("title", f "p.title"),
      ("description", f "p.description"), ("priority", f "p.priority"), ("state", f "p.state")],
    .update "p" [("trash", f "d.id"), ("deleted_at", f "now"),
      ("revision", plus "p.revision" (int 1)), ("updated_at", f "now")]]

def trackerRestoreIssueTemplate : Command where
  name := "tracker_restore_issue_template"
  roles := ["owner", "admin", "member"]
  params := [refParam "root" "tracker_root", refParam "template" "tracker_issue_template",
    param "expected_revision" .int]
  bindings := [bindInput "r" "tracker_root" "root",
    bindInput "p" "tracker_issue_template" "template",
    bindField "d" "tracker_template_deletion" "p" "trash",
    bindField "t" "tracker_team" "p" "team" (optional := true),
    bindField "s" "tracker_state" "p" "state" (optional := true)]
  checks := [templateWorkspace, templateRevisionConflict, templateRevisionExhausted,
    check "template_not_deleted" "Choose a currently deleted template." (f "d.deleted"),
    check "template_state_mismatch" "Reload the current Trash entry."
      (eq (f "d.revision") (f "p.revision")),
    check "template_team_deleted" "Restore the template's team first." (neg (f "t.deleted")),
    check "template_state_inactive" "Restore the template's workflow state first."
      templateRestoreStateAvailable]
  effects := [
    .update "d" [("deleted", .lit (.bool false)), ("revision", plus "p.revision" (int 1)),
      ("actor_id", f "actor"), ("updated_at", f "now")],
    .update "p" [("deleted_at", .lit .none), ("revision", plus "p.revision" (int 1)),
      ("updated_at", f "now")]]

def trackerSeedArchivedIssue : Command where
  name := "tracker_seed_archived_issue"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "item" "tracker_item",
    refParam "node" "tracker_issue_node" false, refParam "placement" "tracker_item" false,
    param "snapshot" .text, param "deleted" .bool, param "revision" .int, param "actor_id" .uuid,
    param "created_at" .timestamp, param "updated_at" .timestamp]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "i" "tracker_item" "item",
    bindInput "n" "tracker_issue_node" "node" (optional := true),
    bindInput "p" "tracker_item" "placement" (optional := true)]
  checks := [archiveIssueKind, archiveIssueWorkspace,
    check "archive_node_mismatch" "Choose the issue's own hierarchy node." archiveSourceNodeMatches,
    check "archive_state_mismatch" "Confirm the issue's current deletion state first."
      (eq (f "i.deleted") (f "input.deleted")),
    capturedPlacementMismatch,
    check "archive_invalid_revision" "Supply the original positive Trash revision."
      (lt (int 0) (f "input.revision"))]
  effects := [
    .create "archive" "tracker_archived_issue" [("root", f "r.id"), ("item", f "i.id"),
      ("node", f "n.id"), ("placement", f "p.id"), ("snapshot", f "input.snapshot"),
      ("deleted", f "input.deleted"), ("revision", f "input.revision"),
      ("actor_id", f "input.actor_id"), ("created_at", f "input.created_at"),
      ("updated_at", f "input.updated_at")]]

def trackerRestoreArchive : Command where
  name := "tracker_restore_archive"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "archive" "tracker_archived_issue",
    param "expected_revision" .int, refParam "tree" "tracker_issue_tree"]
  bindings := [bindInput "r" "tracker_root" "root",
    bindInput "d" "tracker_archived_issue" "archive", bindField "i" "tracker_item" "d" "item",
    bindField "p" "tracker_item" "d" "placement" (optional := true),
    bindField "t" "tracker_team" "i" "team" (optional := true),
    bindField "s" "tracker_state" "i" "state" (optional := true),
    bindInput "g" "tracker_issue_tree" "tree"]
  checks := [archiveIssueKind, archiveIssueWorkspace, archiveWorkspace, archiveStaleRevision,
    archiveRevisionExhausted, archiveAlreadyRestored, archiveIssueAlreadyActive,
    restoredPlacementMismatch, archivePlacementWorkspace, archivePlacementDeleted,
    archiveTeamDeleted, archiveTeamScope, archiveWorkflowScope, archiveStateInactive,
    subissueTreeLoading,
    check "archive_restore_wrong_tree" "Choose the workspace issue hierarchy."
      (eq (f "g.root") (f "r.id")),
    check "archive_restore_requires_node" "Use the original hierarchy node."
      (neg (isSet (f "d.node")))]
  effects := [.update "i" [("deleted", .lit (.bool false))],
    .create "n" "tracker_issue_node" [("item", f "i.id"), ("item_id", f "i.id"),
      ("base_revision", int 0)],
    .create "projection" "tracker_parent_filter_link" [("node", f "n.id"), ("item", f "i.id"),
      ("parent_item", .lit .none)],
    .update "g" [("tick", plus "g.tick" (int 1))],
    .update "d" [("deleted", .lit (.bool false)), ("revision", plus "d.revision" (int 1)),
      ("actor_id", f "actor"), ("updated_at", f "now")]]

def trackerRestoreArchiveWithNode : Command where
  name := "tracker_restore_archive_with_node"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "archive" "tracker_archived_issue",
    param "expected_revision" .int]
  bindings := [bindInput "r" "tracker_root" "root",
    bindInput "d" "tracker_archived_issue" "archive", bindField "i" "tracker_item" "d" "item",
    bindField "p" "tracker_item" "d" "placement" (optional := true),
    bindField "t" "tracker_team" "i" "team" (optional := true),
    bindField "s" "tracker_state" "i" "state" (optional := true),
    bindField "n" "tracker_issue_node" "d" "node",
    bindField "np" "tracker_issue_node" "n" "parent" (optional := true),
    bindField "pi" "tracker_item" "np" "item" (optional := true)]
  checks := [archiveIssueKind, archiveIssueWorkspace, archiveWorkspace, archiveStaleRevision,
    archiveRevisionExhausted, archiveAlreadyRestored, archiveIssueAlreadyActive,
    restoredPlacementMismatch, archivePlacementWorkspace, archivePlacementDeleted,
    archiveTeamDeleted, archiveTeamScope, archiveWorkflowScope, archiveStateInactive,
    archiveNodeMismatch, archiveParentUnavailable]
  effects := [.update "i" [("deleted", .lit (.bool false))],
    .update "d" [("deleted", .lit (.bool false)), ("revision", plus "d.revision" (int 1)),
      ("actor_id", f "actor"), ("updated_at", f "now")]]

def commands : List Command := [
  trackerRegisterIssueNodeWithParentFilter, trackerAttachNewIssueNodeWithParentFilter,
  trackerReparentIssueNodeWithParentFilter, trackerDetachIssueNodeWithParentFilter,
  trackerSeedParentFilterLink, trackerSyncSubissueParent, trackerConfirmParentFilter,
  trackerRemoveBlockingRelation, trackerDeleteIssueTemplate, trackerRestoreIssueTemplate,
  trackerSeedArchivedIssue, trackerRestoreArchive, trackerRestoreArchiveWithNode]

/-! ## Views -/

def trackerTemplateActivityView : View where
  name := "tracker_template_activity"
  root := "tracker_issue_template"
  member := "tracker_template_activity"
  relation := "template"
  reason := str "template revision"
  sort := [{ field := "revision" }]

def trackerCycleCompletionHistoryView : View where
  name := "tracker_cycle_completion_history"
  root := "tracker_cycle"
  member := "tracker_cycle_completion"
  relation := "cycle"
  reason := str "cycle completion receipt"

def trackerRelationActivityView : View where
  name := "tracker_relation_activity"
  root := "tracker_item"
  member := "tracker_relation_activity"
  relation := "issue"
  reason := f "member.event_type"
  sort := [{ field := "occurred_at" }, { field := "revision" }]

def trackerCycleAssignmentActivityView : View where
  name := "tracker_cycle_assignment_activity"
  root := "tracker_item"
  member := "tracker_cycle_assignment_activity"
  relation := "item"
  reason := str "cycle assignment change"
  sort := [{ field := "occurred_at" }]

def trackerActiveIssueTemplatesView : View where
  name := "tracker_active_issue_templates"
  root := "tracker_root"
  member := "tracker_issue_template"
  relation := "root"
  select := neg (isSet (f "member.deleted_at"))
  reason := str "issue template"
  sort := [{ field := "created_at" }]

def trackerTemplateTrashView : View where
  name := "tracker_template_trash"
  root := "tracker_root"
  member := "tracker_template_deletion"
  relation := "root"
  select := f "member.deleted"
  reason := str "deleted template"
  sort := [{ field := "created_at" }]

def trackerLabelActivityView : View where
  name := "tracker_label_activity"
  root := "tracker_label"
  member := "tracker_label_activity"
  relation := "label"
  reason := f "member.event_type"
  sort := [{ field := "occurred_at" }]

def trackerLabelCatalogActivityView : View where
  name := "tracker_label_catalog_activity"
  root := "tracker_root"
  member := "tracker_label_activity"
  relation := "root"
  reason := f "member.event_type"
  sort := [{ field := "occurred_at" }]

def trackerArchivedIssuesView : View where
  name := "tracker_archived_issues"
  root := "tracker_root"
  member := "tracker_archived_issue"
  relation := "root"
  select := f "member.deleted"
  reason := str "issue in Trash"
  sort := [{ field := "created_at" }]

def views : List View := [
  trackerTemplateActivityView, trackerCycleCompletionHistoryView, trackerRelationActivityView,
  trackerCycleAssignmentActivityView, trackerActiveIssueTemplatesView, trackerTemplateTrashView,
  trackerLabelActivityView, trackerLabelCatalogActivityView, trackerArchivedIssuesView]

/-! ## Conditions -/

def conditions : List Condition := [
  { id := "template_restore_state_available"
    meaning := "The retained state is absent or can be picked for a new issue."
    holds := .expr templateRestoreStateAvailable
    examples := [{ env := [], holds := true },
        { env := [("p.state", .str "retired"), ("s.active", .bool false)], holds := false }]
    question := "Is the template's workflow state still available?" },
  { id := "archive_capture_no_placement"
    meaning := "Neither the issue nor capture has placement."
    holds := .expr archiveCaptureNoPlacement
    examples := [{ env := [], holds := true },
        { env := [("i.parent_id", .str "P")], holds := false }]
    question := "Is the captured issue unplaced?" },
  { id := "archive_restore_no_placement"
    meaning := "Neither the issue nor Trash entry has placement."
    holds := .expr archiveRestoreNoPlacement
    examples := [{ env := [], holds := true },
        { env := [("d.placement", .str "P")], holds := false }]
    question := "Is the issue being restored without placement?" },
  { id := "archive_capture_placement_matches"
    meaning := "The supplied placement matches the issue."
    holds := .expr archiveCapturePlacementMatches
    examples := [{ env := [], holds := true },
        { env := [("i.parent_id", .str "P")], holds := false }]
    question := "Does the capture use the original placement?" },
  { id := "archive_restore_placement_matches"
    meaning := "The saved placement matches the issue."
    holds := .expr archiveRestorePlacementMatches
    examples := [{ env := [], holds := true },
        { env := [("i.parent_id", .str "P")], holds := false }]
    question := "Does this restore use the original placement?" },
  { id := "archive_source_node_matches"
    meaning := "An optional captured node belongs to the issue."
    holds := .expr archiveSourceNodeMatches
    examples := [{ env := [], holds := true },
        { env := [("input.node", .str "N"), ("n.item", .str "A"), ("i.id", .str "B")]
          holds := false }]
    question := "Does the node belong to this issue?" },
  { id := "archive_state_available"
    meaning := "The retained workflow state has not been retired."
    holds := .expr archiveStateAvailable
    examples := [{ env := [], holds := true },
        { env := [("i.state", .str "S"), ("s.active", .bool false)], holds := false }]
    question := "Can the issue use its saved state?" },
  { id := "archive_team_in_workspace"
    meaning := "The retained team belongs to the workspace."
    holds := .expr archiveTeamInWorkspace
    examples := [{ env := [], holds := true },
        { env := [("i.team", .str "T"), ("t.root", .str "A"), ("r.id", .str "B")], holds := false }]
    question := "Is the issue's old team in this workspace?" },
  { id := "archive_workflow_matches"
    meaning := "The retained workflow state belongs to this team."
    holds := .expr archiveWorkflowMatches
    examples := [{ env := [], holds := true },
        { env := [("i.state", .str "S"), ("s.team", .str "A"), ("t.id", .str "B")], holds := false }]
    question := "Does the issue's old state belong to its team?" },
  { id := "archive_placement_in_workspace"
    meaning := "The retained placement is in this workspace."
    holds := .expr archivePlacementInWorkspace
    examples := [{ env := [], holds := true },
        { env := [("d.placement", .str "P"), ("p.root", .str "A"), ("r.id", .str "B")]
          holds := false }]
    question := "Is the issue's old placement in this workspace?" },
  { id := "archive_parent_live_issue"
    meaning := "The hierarchy parent is an active issue."
    holds := .expr activeSubissueParent
    examples := [{ env := [("pi.kind", .str "issue"), ("pi.deleted", .bool false)], holds := true },
        { env := [], holds := false }]
    question := "Can this parent contain a restored issue?" },
  { id := "archive_parent_available"
    meaning := "The issue is top-level or its parent is active."
    holds := .expr archiveParentAvailable
    examples := [{ env := [], holds := true }, { env := [("n.parent", .str "P")], holds := false }]
    question := "Is the issue's original sub-issue parent available?" }]

/-! ## Labels and purposes -/

def notes : List Note := [
  label (.field "tracker_parent_filter_link" "node") "Child hierarchy node",
  label (.field "tracker_parent_filter_link" "item") "Child issue",
  label (.field "tracker_parent_filter_link" "parent_item") "Parent issue",
  label (.field "tracker_issue_tree" "parent_filter_tick") "Verified hierarchy version" "revisions",
  label (.field "tracker_item" "subissue_parent_node_count") "Active sub-issues" "issues",
  { subject := .total "tracker_item" "subissue_parent_node_count"
    purpose := "Find issues that have active sub-issues." },
  label (.input "tracker_register_issue_node_with_parent_filter" "item") "item",
  label (.input "tracker_register_issue_node_with_parent_filter" "tree") "tree",
  { subject := .command "tracker_register_issue_node_with_parent_filter"
    purpose := "Keep the parent issue filter current with the hierarchy." },
  label (.input "tracker_attach_new_issue_node_with_parent_filter" "item") "item",
  label (.input "tracker_attach_new_issue_node_with_parent_filter" "tree") "tree",
  label (.input "tracker_attach_new_issue_node_with_parent_filter" "parent") "parent",
  { subject := .command "tracker_attach_new_issue_node_with_parent_filter"
    purpose := "Keep the parent issue filter current with the hierarchy." },
  label (.input "tracker_reparent_issue_node_with_parent_filter" "node") "node",
  label (.input "tracker_reparent_issue_node_with_parent_filter" "tree") "tree",
  label (.input "tracker_reparent_issue_node_with_parent_filter" "parent") "parent",
  label (.input "tracker_reparent_issue_node_with_parent_filter" "projection") "projection",
  { subject := .command "tracker_reparent_issue_node_with_parent_filter"
    purpose := "Keep the parent issue filter current with the hierarchy." },
  label (.input "tracker_detach_issue_node_with_parent_filter" "node") "node",
  label (.input "tracker_detach_issue_node_with_parent_filter" "tree") "tree",
  label (.input "tracker_detach_issue_node_with_parent_filter" "projection") "projection",
  { subject := .command "tracker_detach_issue_node_with_parent_filter"
    purpose := "Keep the parent issue filter current with the hierarchy." },
  label (.input "tracker_seed_parent_filter_link" "node") "node",
  { subject := .command "tracker_seed_parent_filter_link"
    purpose := "Keep the parent issue filter current with the hierarchy." },
  label (.input "tracker_sync_subissue_parent" "projection") "projection",
  { subject := .command "tracker_sync_subissue_parent"
    purpose := "Keep the parent issue filter current with the hierarchy." },
  label (.input "tracker_confirm_parent_filter" "tree") "tree",
  label (.input "tracker_confirm_parent_filter" "tick") "Verified hierarchy version" "revisions",
  { subject := .command "tracker_confirm_parent_filter"
    purpose := "Keep the parent issue filter current with the hierarchy." },
  label (.field "tracker_template_activity" "template") "Edited issue template",
  label (.field "tracker_template_activity" "revision") "Saved version" "revisions",
  label (.field "tracker_template_activity" "occurred_at") "Time of save",
  purpose (.view "tracker_template_activity") "Read template activity in revision order.",
  { subject := .view "tracker_cycle_completion_history"
    purpose := "Read the checked plan that captured a cycle's progress before rollover." },
  { subject := .command "tracker_remove_blocking_relation"
    purpose := "Remove an existing blocking edge and update the issue's blocker count." },
  label (.input "tracker_remove_blocking_relation" "set") "set",
  label (.input "tracker_remove_blocking_relation" "relation") "relation",
  { subject := .input "tracker_remove_blocking_relation" "expected_revision"
    label := "Last seen revision"
    unit := some "revisions" },
  label (.input "tracker_remove_blocking_relation" "note") "note",
  label (.field "tracker_relation_activity" "issue") "Issue with the changed relation",
  label (.field "tracker_relation_activity" "relation") "Changed relation",
  label (.field "tracker_relation_activity" "kind") "Relation kind",
  label (.field "tracker_relation_activity" "event_type") "Relation change",
  label (.field "tracker_relation_activity" "revision") "Saved revision" "revisions",
  label (.field "tracker_relation_activity" "occurred_at") "Time of change",
  purpose (.view "tracker_relation_activity") "Read recorded relation changes for an issue.",
  label (.field "tracker_cycle_assignment_activity" "item") "Issue with the changed cycle",
  label (.field "tracker_cycle_assignment_activity" "team") "Issue team",
  label (.field "tracker_cycle_assignment_activity" "previous_cycle") "Previous cycle",
  label (.field "tracker_cycle_assignment_activity" "next_cycle") "New cycle",
  label (.field "tracker_cycle_assignment_activity" "occurred_at") "Time of change",
  purpose (.view "tracker_cycle_assignment_activity") "Read an issue's recorded cycle assignments.",
  purpose (.view "tracker_template_trash") "Read deleted issue templates for restoration.",
  purpose (.view "tracker_active_issue_templates") "Read usable issue templates.",
  label (.field "tracker_template_deletion" "root") "root",
  label (.field "tracker_template_deletion" "template") "template",
  label (.field "tracker_template_deletion" "team") "team",
  label (.field "tracker_template_deletion" "name") "name",
  label (.field "tracker_template_deletion" "title") "title",
  label (.field "tracker_template_deletion" "description") "description",
  label (.field "tracker_template_deletion" "priority") "priority" "priority levels",
  label (.field "tracker_template_deletion" "state") "state",
  label (.field "tracker_template_deletion" "object_revision") "object_revision" "revisions",
  label (.field "tracker_template_deletion" "object_created_at") "object_created_at",
  label (.field "tracker_template_deletion" "object_updated_at") "object_updated_at",
  label (.field "tracker_template_deletion" "deleted") "deleted",
  label (.field "tracker_template_deletion" "revision") "revision" "revisions",
  label (.field "tracker_template_deletion" "actor_id") "actor_id",
  label (.field "tracker_template_deletion" "created_at") "created_at",
  label (.field "tracker_template_deletion" "updated_at") "updated_at",
  label (.input "tracker_delete_issue_template" "root") "root",
  label (.input "tracker_delete_issue_template" "template") "template",
  label (.input "tracker_delete_issue_template" "expected_revision") "expected_revision" "revisions",
  purpose (.command "tracker_delete_issue_template") "Keep a copy of the template in Trash.",
  label (.input "tracker_restore_issue_template" "root") "root",
  label (.input "tracker_restore_issue_template" "template") "template",
  { subject := .input "tracker_restore_issue_template" "expected_revision"
    label := "expected_revision"
    unit := some "revisions" },
  purpose (.command "tracker_restore_issue_template") "Restore the currently deleted template.",
  label (.field "tracker_issue_template" "trash") "Latest deletion record",
  label (.field "tracker_issue_template" "deleted_at") "Time of deletion",
  label (.field "tracker_label_activity" "root") "Tracker workspace",
  label (.field "tracker_label_activity" "label") "Changed label",
  label (.field "tracker_label_activity" "name") "Name at the time of the change",
  label (.field "tracker_label_activity" "color") "Color at the time of the change",
  label (.field "tracker_label_activity" "event_type") "Catalog change",
  label (.field "tracker_label_activity" "occurred_at") "Time of change",
  purpose (.view "tracker_label_activity") "Read changes for a particular label.",
  purpose (.view "tracker_label_catalog_activity") "Read changes to the label catalog.",
  label (.field "tracker_archived_issue" "root") "root",
  label (.field "tracker_archived_issue" "item") "item",
  label (.field "tracker_archived_issue" "node") "node",
  label (.field "tracker_archived_issue" "placement") "placement",
  label (.field "tracker_archived_issue" "snapshot") "snapshot",
  label (.field "tracker_archived_issue" "deleted") "deleted",
  label (.field "tracker_archived_issue" "revision") "revision" "revisions",
  label (.field "tracker_archived_issue" "actor_id") "actor_id",
  label (.field "tracker_archived_issue" "created_at") "created_at",
  label (.field "tracker_archived_issue" "updated_at") "updated_at",
  label (.input "tracker_seed_archived_issue" "root") "root",
  label (.input "tracker_seed_archived_issue" "item") "item",
  label (.input "tracker_seed_archived_issue" "node") "node",
  label (.input "tracker_seed_archived_issue" "placement") "placement",
  label (.input "tracker_seed_archived_issue" "snapshot") "snapshot",
  label (.input "tracker_seed_archived_issue" "deleted") "deleted",
  label (.input "tracker_seed_archived_issue" "revision") "revision" "revisions",
  label (.input "tracker_seed_archived_issue" "actor_id") "actor_id",
  label (.input "tracker_seed_archived_issue" "created_at") "created_at",
  label (.input "tracker_seed_archived_issue" "updated_at") "updated_at",
  { subject := .command "tracker_seed_archived_issue"
    purpose := "Keep the captured Trash entry and its author and revision." },
  label (.input "tracker_restore_archive" "root") "root",
  label (.input "tracker_restore_archive" "archive") "archive",
  label (.input "tracker_restore_archive" "expected_revision") "expected_revision" "revisions",
  label (.input "tracker_restore_archive" "tree") "tree",
  { subject := .command "tracker_restore_archive"
    purpose := "Restore the original issue and retain its placement and history." },
  label (.input "tracker_restore_archive_with_node" "root") "root",
  label (.input "tracker_restore_archive_with_node" "archive") "archive",
  { subject := .input "tracker_restore_archive_with_node" "expected_revision"
    label := "expected_revision"
    unit := some "revisions" },
  { subject := .command "tracker_restore_archive_with_node"
    purpose := "Restore the original issue and retain its placement and history." },
  purpose (.view "tracker_archived_issues") "Read captured issues that are still in Trash."]

end History

end Curvier
