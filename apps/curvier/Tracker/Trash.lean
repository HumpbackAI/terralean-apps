import Tracker.History

/-!
# Trash, work sessions and issue creators

Deleting issues to Trash, ending an agent's work, the date an issue joined its cycle, label
activity on issues and the creator of each issue.
-/

open Memex Memex.KernelApp Memex.KernelAppStd Memex.DerivedTypes

namespace Curvier

/-! Expressions and checks that several commands share. -/

def archiveIssueNotActive : Check :=
  check "archive_issue_not_active" "Choose an issue that has not been deleted."
    (neg (f "i.deleted"))

def parentFilterTreeChangedBeforeDelete : Check :=
  check "parent_filter_tree_changed" "Refresh the hierarchy before deleting this issue."
    (eq (f "g.tick") (f "g.parent_filter_tick"))

def archiveIssueHasChildren : Check :=
  check "archive_issue_has_children" "Move or delete the active sub-issues first."
    (eq (f "i.subissue_parent_node_count") (int 0))

namespace Trash

/-! ## Record types -/

def trackerIssueDeletionRequest : RecordType where
  id := "tracker_issue_deletion_request"
  fields := [ref "item" "tracker_item", fld "request" .text true]

def trackerIssueLabelActivity : RecordType where
  id := "tracker_issue_label_activity"
  fields := [ref "issue" "tracker_item", ref "label" "tracker_label", fld "name" .str true,
    fld "color" .str true, fld "actor_id" .uuid true, choice "event_type" ["applied", "removed"],
    fld "occurred_at" .timestamp true]

def types : List RecordType := [trackerIssueDeletionRequest, trackerIssueLabelActivity]

/-! ## Follow-on writes -/

def followOns : List FollowOn := [
  { id := "tracker_project_issue_cycle_added_at"
    typeID := "tracker_cycle_assignment"
    generation := 1
    condition := fieldIsNot "__derive_event" "delete"
    actions := [
        { id := "project_issue_cycle_added_at"
          kind := .update
          typeID := "tracker_item"
          generation := 1
          fields := [
              { fieldID := "cycle_added_at"
                expression := .ite (isSet (f "cycle")) (f "updated_at") (.lit .none) }]
          targetField := some "item" }] },
  { id := "tracker_record_agent_issue_creator"
    typeID := "tracker_agent_activity"
    generation := 1
    condition := both (fieldIs "__derive_event" "create")
        (both (fieldIs "action" "created") (isSet (f "actor_id")))
    actions := [
        { id := "record_creator"
          kind := .update
          typeID := "tracker_item"
          generation := 1
          fields := [{ fieldID := "creator_id", expression := f "actor_id" }]
          targetField := some "item" }] }]

/-! ## Commands -/

def trackerDeleteIssueToTrash : Command where
  name := "tracker_delete_issue_to_trash"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "item" "tracker_item",
    refParam "node" "tracker_issue_node", refParam "tree" "tracker_issue_tree",
    refParam "placement" "tracker_item" false, param "snapshot" .text, param "request" .text]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "i" "tracker_item" "item",
    bindInput "n" "tracker_issue_node" "node", bindInput "g" "tracker_issue_tree" "tree",
    bindInput "p" "tracker_item" "placement" (optional := true)]
  checks := [archiveIssueKind, archiveIssueWorkspace, archiveIssueNotActive, archiveNodeMismatch,
    subissueTreeMismatch, subissueTreeLoading, parentFilterTreeChangedBeforeDelete,
    archiveIssueHasChildren, capturedPlacementMismatch]
  effects := [
    .create "d" "tracker_archived_issue" [("deleted", .lit (.bool true)), ("actor_id", f "actor"),
      ("updated_at", f "now"), ("placement", f "p.id"), ("restore_node", f "n.id"),
      ("snapshot", f "input.snapshot"), ("root", f "r.id"), ("item", f "i.id"), ("revision", int 1),
      ("created_at", f "now")],
    .update "i" [("deleted", .lit (.bool true))],
    .create "receipt" "tracker_issue_deletion_request" [("item", f "i.id"),
      ("request", f "input.request")]]

def trackerDeleteRestoredIssue : Command where
  name := "tracker_delete_restored_issue"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "item" "tracker_item",
    refParam "node" "tracker_issue_node", refParam "tree" "tracker_issue_tree",
    refParam "placement" "tracker_item" false, param "snapshot" .text, param "request" .text,
    refParam "archive" "tracker_archived_issue", param "trash_revision" .int]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "i" "tracker_item" "item",
    bindInput "n" "tracker_issue_node" "node", bindInput "g" "tracker_issue_tree" "tree",
    bindInput "p" "tracker_item" "placement" (optional := true),
    bindInput "d" "tracker_archived_issue" "archive"]
  checks := [archiveIssueKind, archiveIssueWorkspace, archiveIssueNotActive, archiveNodeMismatch,
    subissueTreeMismatch, subissueTreeLoading, parentFilterTreeChangedBeforeDelete,
    archiveIssueHasChildren, capturedPlacementMismatch, archiveWorkspace,
    check "archive_issue_mismatch" "Choose this issue's Trash entry." (eq (f "i.id") (f "d.item")),
    check "archive_stale_revision" "Reload Trash before deleting the issue."
      (eq (f "d.revision") (f "input.trash_revision")),
    archiveRevisionExhausted,
    check "archive_already_deleted" "Choose an issue that has been restored." (neg (f "d.deleted"))]
  effects := [
    .update "d" [("deleted", .lit (.bool true)), ("actor_id", f "actor"), ("updated_at", f "now"),
      ("placement", f "p.id"), ("restore_node", f "n.id"), ("snapshot", f "input.snapshot"),
      ("revision", plus "d.revision" (int 1))],
    .update "i" [("deleted", .lit (.bool true))],
    .create "receipt" "tracker_issue_deletion_request" [("item", f "i.id"),
      ("request", f "input.request")]]

def trackerRestoreAfterLiveDeletion : Command where
  name := "tracker_restore_after_live_deletion"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "archive" "tracker_archived_issue",
    param "expected_revision" .int]
  bindings := [bindInput "r" "tracker_root" "root",
    bindInput "d" "tracker_archived_issue" "archive", bindField "i" "tracker_item" "d" "item",
    bindField "p" "tracker_item" "d" "placement" (optional := true),
    bindField "t" "tracker_team" "i" "team" (optional := true),
    bindField "s" "tracker_state" "i" "state" (optional := true),
    bindField "n" "tracker_issue_node" "d" "restore_node",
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

def trackerAdministratorEndWork : Command where
  name := "tracker_administrator_end_work"
  roles := ["owner", "admin"]
  params := [refParam "session" "tracker_agent_session", param "note" .markdown false]
  bindings := [bindInput "c" "tracker_agent_session" "session",
    bindField "i" "tracker_item" "c" "item"]
  checks := [notCurrentClaim, leaseExpired,
    check "work_session_already_ended" "Choose the issue's active work session."
      (fieldIs "c.state" "active")]
  effects := [
    .update "c" [("state", str "released"), ("ended_at", f "now"), ("end_reason", str "released")],
    .create "a" "tracker_agent_activity" [("root", f "i.root"), ("item", f "i.id"),
      ("session", f "c.id"), ("actor_id", f "actor"), ("worker", f "c.worker"),
      ("model", f "c.model"), ("action", str "ended"), ("occurred_at", f "now"),
      ("note", f "input.note")]]

def trackerSyncCycleAddedDate : Command where
  name := "tracker_sync_cycle_added_date"
  roles := ["owner"]
  params := [refParam "assignment" "tracker_cycle_assignment"]
  bindings := [bindInput "a" "tracker_cycle_assignment" "assignment",
    bindField "i" "tracker_item" "a" "item"]
  checks := [notATrashIssue]
  effects := [
    .update "i" [("cycle_added_at", .ite (isSet (f "a.cycle")) (f "a.updated_at") (.lit .none))]]

def trackerApplyLabelWithActivity : Command where
  name := "tracker_apply_label_with_activity"
  params := [refParam "item" "tracker_item", refParam "label" "tracker_label"]
  bindings := [bindInput "i" "tracker_item" "item", bindInput "l" "tracker_label" "label"]
  checks := [notAnActiveIssue, foreignTrackerLabel, foreignTeamLabel, archivedLabel,
    groupedLabelRequiresSlot, labelGroupMoveInProgressL]
  effects := [.addLink "i" "labels" (f "l.id"), .addLink "l" "issues" (f "i.id"),
    .create "applied_event" "tracker_issue_label_activity" [("issue", f "i.id"),
      ("label", f "l.id"), ("name", f "l.name"), ("color", f "l.color"), ("actor_id", f "actor"),
      ("event_type", str "applied"), ("occurred_at", f "now")]]

def trackerRemoveLabelWithActivity : Command where
  name := "tracker_remove_label_with_activity"
  params := [refParam "item" "tracker_item", refParam "label" "tracker_label"]
  bindings := [bindInput "i" "tracker_item" "item", bindInput "l" "tracker_label" "label"]
  checks := [notAnActiveIssue, foreignTrackerLabel, foreignTeamLabel, groupedLabelRequiresSlot,
    labelGroupMoveInProgressL]
  effects := [.removeLink "i" "labels" (f "l.id"), .removeLink "l" "issues" (f "i.id"),
    .create "removed_event" "tracker_issue_label_activity" [("issue", f "i.id"),
      ("label", f "l.id"), ("name", f "l.name"), ("color", f "l.color"), ("actor_id", f "actor"),
      ("event_type", str "removed"), ("occurred_at", f "now")]]

def trackerFirstGroupedLabelWithActivity : Command where
  name := "tracker_first_grouped_label_with_activity"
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
    .addLink "i" "labels" (f "l.id"), .addLink "l" "issues" (f "i.id"),
    .create "applied_event" "tracker_issue_label_activity" [("issue", f "i.id"),
      ("label", f "l.id"), ("name", f "l.name"), ("color", f "l.color"), ("actor_id", f "actor"),
      ("event_type", str "applied"), ("occurred_at", f "now")]]

def trackerSelectGroupedLabelWithActivity : Command where
  name := "tracker_select_grouped_label_with_activity"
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
    .addLink "l" "issues" (f "i.id"),
    .create "applied_event" "tracker_issue_label_activity" [("issue", f "i.id"),
      ("label", f "l.id"), ("name", f "l.name"), ("color", f "l.color"), ("actor_id", f "actor"),
      ("event_type", str "applied"), ("occurred_at", f "now")]]

def trackerReplaceGroupedLabelWithActivity : Command where
  name := "tracker_replace_grouped_label_with_activity"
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
    .addLink "l" "issues" (f "i.id"),
    .create "removed_event" "tracker_issue_label_activity" [("issue", f "i.id"),
      ("label", f "previous.id"), ("name", f "previous.name"), ("color", f "previous.color"),
      ("actor_id", f "actor"), ("event_type", str "removed"), ("occurred_at", f "now")],
    .create "applied_event" "tracker_issue_label_activity" [("issue", f "i.id"),
      ("label", f "l.id"), ("name", f "l.name"), ("color", f "l.color"), ("actor_id", f "actor"),
      ("event_type", str "applied"), ("occurred_at", f "now")]]

def trackerClearGroupedLabelWithActivity : Command where
  name := "tracker_clear_grouped_label_with_activity"
  roles := ["owner", "admin", "member"]
  params := [refParam "slot" "tracker_issue_label_group_slot", refParam "previous" "tracker_label"]
  bindings := [bindInput "slot" "tracker_issue_label_group_slot" "slot",
    bindField "i" "tracker_item" "slot" "item", bindField "g" "tracker_label" "slot" "group",
    bindInput "previous" "tracker_label" "previous"]
  checks := [notAnActiveIssue, foreignIssueGroupWorkspace, foreignIssueGroupTeam,
    groupSelectionChanged, labelGroupMoveInProgressG, labelGroupMoveInProgressPrevious]
  effects := [.update "slot" [("selected", .lit .none)], .removeLink "i" "labels" (f "previous.id"),
    .removeLink "previous" "issues" (f "i.id"),
    .create "removed_event" "tracker_issue_label_activity" [("issue", f "i.id"),
      ("label", f "previous.id"), ("name", f "previous.name"), ("color", f "previous.color"),
      ("actor_id", f "actor"), ("event_type", str "removed"), ("occurred_at", f "now")]]

def trackerCreateIssueWithCreator : Command where
  name := "tracker_create_issue_with_creator"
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
      ("status", .ite (isSet (f "input.status")) (f "input.status") (str "backlog")),
      ("creator_id", f "actor"), ("creator_on_creation", .lit (.bool true))]]

def trackerCreateTeamIssueWithCreator : Command where
  name := "tracker_create_team_issue_with_creator"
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
      ("state", f "s.id"), ("status", f "s.status"), ("creator_id", f "actor"),
      ("creator_on_creation", .lit (.bool true))]]

def trackerCreateChildIssueWithCreator : Command where
  name := "tracker_create_child_issue_with_creator"
  params := [refParam "root" "tracker_root", param "title" .str,
    param "description" .markdown false, param "priority" .int false, param "status" .str false,
    refParam "parent" "tracker_item"]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "p" "tracker_item" "parent"]
  checks := [emptyTitle, invalidPriority, emptyStatus, invalidIssueParent, deletedIssueParent,
    wrongParentTracker]
  effects := [.update "r" [("next_position", plus "r.next_position" (int 1))],
    .create "i" "tracker_item" [("root", f "r.id"), ("kind", str "issue"),
      ("title", f "input.title"),
      ("description", .ite (isSet (f "input.description")) (f "input.description") (str "")),
      ("priority", .ite (isSet (f "input.priority")) (f "input.priority") (int 0)),
      ("position", f "r.next_position"), ("legacy_revision", int 1), ("metadata", str emptyObject),
      ("deleted", .lit (.bool false)), ("created_at", f "now"), ("updated_at", f "now"),
      ("status", .ite (isSet (f "input.status")) (f "input.status") (str "backlog")),
      ("parent_id", f "p.id"), ("creator_id", f "actor"),
      ("creator_on_creation", .lit (.bool true))],
    .create "edge" "tracker_placement" [("item", f "i.id"), ("anchor", f "p.id"),
      ("position", f "r.next_position"), ("direct", .lit (.bool true))]]

def trackerCreateTeamChildIssueWithCreator : Command where
  name := "tracker_create_team_child_issue_with_creator"
  params := [refParam "root" "tracker_root", param "title" .str,
    param "description" .markdown false, param "priority" .int false,
    refParam "state" "tracker_state", refParam "parent" "tracker_item"]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "s" "tracker_state" "state",
    bindField "t" "tracker_team" "s" "team", bindInput "p" "tracker_item" "parent"]
  checks := [emptyTitle, invalidPriority, unavailableState, wrongTrackerRoot, deletedTeam,
    issueNumbersExhausted, invalidIssueParent, deletedIssueParent, wrongParentTracker]
  effects := [.update "r" [("next_position", plus "r.next_position" (int 1))],
    .update "t" [("next_number", plus "t.next_number" (int 1))],
    .create "i" "tracker_item" [("root", f "r.id"), ("kind", str "issue"),
      ("title", f "input.title"),
      ("description", .ite (isSet (f "input.description")) (f "input.description") (str "")),
      ("priority", .ite (isSet (f "input.priority")) (f "input.priority") (int 0)),
      ("position", f "r.next_position"), ("legacy_revision", int 1), ("metadata", str emptyObject),
      ("deleted", .lit (.bool false)), ("created_at", f "now"), ("updated_at", f "now"),
      ("team", f "t.id"), ("team_key", f "t.key"), ("number", f "t.next_number"),
      ("state", f "s.id"), ("status", f "s.status"), ("parent_id", f "p.id"),
      ("creator_id", f "actor"), ("creator_on_creation", .lit (.bool true))],
    .create "edge" "tracker_placement" [("item", f "i.id"), ("anchor", f "p.id"),
      ("position", f "r.next_position"), ("direct", .lit (.bool true))]]

def trackerCreateTemplateIssueWithCreator : Command where
  name := "tracker_create_template_issue_with_creator"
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
      ("template_id", f "origin.id"), ("template_revision", f "input.template_revision"),
      ("creator_id", f "actor"), ("creator_on_creation", .lit (.bool true))]]

def trackerCreateTeamTemplateIssueWithCreator : Command where
  name := "tracker_create_team_template_issue_with_creator"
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
      ("template_id", f "origin.id"), ("template_revision", f "input.template_revision"),
      ("creator_id", f "actor"), ("creator_on_creation", .lit (.bool true))]]

def trackerCreateTemplateChildIssueWithCreator : Command where
  name := "tracker_create_template_child_issue_with_creator"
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
      ("template_revision", f "input.template_revision"), ("creator_id", f "actor"),
      ("creator_on_creation", .lit (.bool true))],
    .create "edge" "tracker_placement" [("item", f "i.id"), ("anchor", f "p.id"),
      ("position", f "r.next_position"), ("direct", .lit (.bool true))]]

def trackerCreateTeamTemplateChildIssueWithCreator : Command where
  name := "tracker_create_team_template_child_issue_with_creator"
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
      ("template_revision", f "input.template_revision"), ("creator_id", f "actor"),
      ("creator_on_creation", .lit (.bool true))],
    .create "edge" "tracker_placement" [("item", f "i.id"), ("anchor", f "p.id"),
      ("position", f "r.next_position"), ("direct", .lit (.bool true))]]

def trackerSeedIssueCreator : Command where
  name := "tracker_seed_issue_creator"
  roles := ["owner"]
  params := [refParam "item" "tracker_item", param "creator" .uuid]
  bindings := [bindInput "i" "tracker_item" "item"]
  checks := [check "creator_not_an_issue" "Choose an issue." (fieldIs "i.kind" "issue"),
    check "creator_already_recorded" "Use the issue's recorded creator."
      (neg (isSet (f "i.creator_id")))]
  effects := [.update "i" [("creator_id", f "input.creator")]]

def commands : List Command := [
  trackerDeleteIssueToTrash, trackerDeleteRestoredIssue, trackerRestoreAfterLiveDeletion,
  trackerAdministratorEndWork, trackerSyncCycleAddedDate, trackerApplyLabelWithActivity,
  trackerRemoveLabelWithActivity, trackerFirstGroupedLabelWithActivity,
  trackerSelectGroupedLabelWithActivity, trackerReplaceGroupedLabelWithActivity,
  trackerClearGroupedLabelWithActivity, trackerCreateIssueWithCreator,
  trackerCreateTeamIssueWithCreator, trackerCreateChildIssueWithCreator,
  trackerCreateTeamChildIssueWithCreator, trackerCreateTemplateIssueWithCreator,
  trackerCreateTeamTemplateIssueWithCreator, trackerCreateTemplateChildIssueWithCreator,
  trackerCreateTeamTemplateChildIssueWithCreator, trackerSeedIssueCreator]

/-! ## Views -/

def trackerItemWorkSessionsView : View where
  name := "tracker_item_work_sessions"
  root := "tracker_item"
  member := "tracker_agent_session"
  relation := "item"
  reason := f "member.state"
  sort := [{ field := "claimed_at", descending := true }]

def trackerCycleFilterContextView : View where
  name := "tracker_cycle_filter_context"
  root := "tracker_team"
  member := "tracker_cycle"
  relation := "team"
  reason := str "cycle start used for issue filters"
  sort := [{ field := "starts_at" }]

def trackerIssueLabelActivityView : View where
  name := "tracker_issue_label_activity"
  root := "tracker_item"
  member := "tracker_issue_label_activity"
  relation := "issue"
  reason := f "member.event_type"
  sort := [{ field := "occurred_at" }]

def views : List View := [
  trackerItemWorkSessionsView, trackerCycleFilterContextView, trackerIssueLabelActivityView]

/-! ## Conditions -/

def conditions : List Condition := [
  { id := "cycle_date_has_cycle"
    meaning := "The assignment still points to a cycle."
    holds := .expr (isSet (f "a.cycle"))
    examples := [{ env := [("a.cycle", .str "C")], holds := true }, { env := [], holds := false }]
    question := "Is the issue currently assigned to a cycle?" },
  { id := "creator_is_issue"
    meaning := "Only issues have this creator field."
    holds := .expr (fieldIs "i.kind" "issue")
    examples := [{ env := [("i.kind", .str "issue")], holds := true },
        { env := [("i.kind", .str "project")], holds := false }]
    question := "Is this a tracker issue?" },
  { id := "creator_is_unset"
    meaning := "A captured creator cannot be replaced."
    holds := .expr (neg (isSet (f "i.creator_id")))
    examples := [{ env := [], holds := true },
        { env := [("i.creator_id", .str "creator")], holds := false }]
    question := "Does the issue still need its original creator?" }]

/-! ## Decisions -/

def decisions : List AppDecision := [
  { id := "cycle_added_date_value"
    question := "Which cycle assignment date belongs on this issue?"
    purpose := "Use the recorded assignment time while a current cycle exists."
    command := "tracker_sync_cycle_added_date"
    decides := .value "i" "cycle_added_at"
    outcomes := [
        { name := "Keep the recorded date"
          when := .cond "cycle_date_has_cycle"
          value := some (f "a.updated_at") }]
    otherwise := { name := "Clear the date of the removed cycle", value := some (.lit .none) } }]

/-! ## Labels and purposes -/

def notes : List Note := [
  label (.field "tracker_archived_issue" "restore_node") "Hierarchy node at the live deletion",
  label (.field "tracker_issue_deletion_request" "item") "Deleted issue",
  label (.field "tracker_issue_deletion_request" "request") "Exact retained deletion request",
  label (.input "tracker_delete_issue_to_trash" "root") "root",
  label (.input "tracker_delete_issue_to_trash" "item") "item",
  label (.input "tracker_delete_issue_to_trash" "node") "node",
  label (.input "tracker_delete_issue_to_trash" "tree") "tree",
  label (.input "tracker_delete_issue_to_trash" "placement") "placement",
  label (.input "tracker_delete_issue_to_trash" "snapshot") "snapshot",
  label (.input "tracker_delete_issue_to_trash" "request") "request",
  { subject := .command "tracker_delete_issue_to_trash"
    purpose := "Move an issue to Trash and preserve the issue and its links." },
  label (.input "tracker_delete_restored_issue" "root") "root",
  label (.input "tracker_delete_restored_issue" "item") "item",
  label (.input "tracker_delete_restored_issue" "node") "node",
  label (.input "tracker_delete_restored_issue" "tree") "tree",
  label (.input "tracker_delete_restored_issue" "placement") "placement",
  label (.input "tracker_delete_restored_issue" "snapshot") "snapshot",
  label (.input "tracker_delete_restored_issue" "request") "request",
  label (.input "tracker_delete_restored_issue" "archive") "archive",
  label (.input "tracker_delete_restored_issue" "trash_revision") "trash_revision" "revisions",
  { subject := .command "tracker_delete_restored_issue"
    purpose := "Move an issue to Trash and preserve the issue and its links." },
  label (.input "tracker_restore_after_live_deletion" "root") "root",
  label (.input "tracker_restore_after_live_deletion" "archive") "archive",
  { subject := .input "tracker_restore_after_live_deletion" "expected_revision"
    label := "expected_revision"
    unit := some "revisions" },
  purpose (.command "tracker_restore_after_live_deletion") "Restore a deleted issue.",
  purpose (.view "tracker_item_work_sessions") "Read the issue's work sessions and leases.",
  { subject := .command "tracker_administrator_end_work"
    purpose := "End the current live claim as an administrator." },
  label (.input "tracker_administrator_end_work" "session") "The current work session",
  label (.input "tracker_administrator_end_work" "note") "Reason for ending the session",
  label (.field "tracker_item" "cycle_added_at") "Time the issue joined its current cycle",
  label (.input "tracker_sync_cycle_added_date" "assignment") "Current issue cycle assignment",
  { subject := .command "tracker_sync_cycle_added_date"
    purpose := "Restore the issue's recorded cycle assignment date." },
  { subject := .view "tracker_cycle_filter_context"
    purpose := "Read a team's cycle starts when filtering by when issues joined their cycles." },
  label (.field "tracker_issue_label_activity" "issue") "Issue with the changed label",
  label (.field "tracker_issue_label_activity" "label") "Changed label",
  label (.field "tracker_issue_label_activity" "name") "Label name at the time of change",
  label (.field "tracker_issue_label_activity" "color") "Label color at the time of change",
  label (.field "tracker_issue_label_activity" "actor_id") "Member changing the issue's label",
  label (.field "tracker_issue_label_activity" "event_type") "Membership change",
  label (.field "tracker_issue_label_activity" "occurred_at") "Time of change",
  purpose (.view "tracker_issue_label_activity") "Read recorded label changes for an issue.",
  purpose (.command "tracker_apply_label_with_activity") "Apply a label and record its addition.",
  label (.input "tracker_apply_label_with_activity" "item") "Issue",
  label (.input "tracker_apply_label_with_activity" "label") "Selected label",
  purpose (.command "tracker_remove_label_with_activity") "Remove a label and record its removal.",
  label (.input "tracker_remove_label_with_activity" "item") "Issue",
  label (.input "tracker_remove_label_with_activity" "label") "Selected label",
  { subject := .command "tracker_first_grouped_label_with_activity"
    purpose := "Apply and record the issue's first label in its group." },
  label (.input "tracker_first_grouped_label_with_activity" "item") "Issue",
  label (.input "tracker_first_grouped_label_with_activity" "label") "Selected label",
  { subject := .command "tracker_select_grouped_label_with_activity"
    purpose := "Apply and record a label in a cleared group." },
  { subject := .input "tracker_select_grouped_label_with_activity" "slot"
    label := "Issue's selection in the group" },
  label (.input "tracker_select_grouped_label_with_activity" "label") "Selected label",
  { subject := .command "tracker_replace_grouped_label_with_activity"
    purpose := "Replace the label selection and record both membership changes." },
  { subject := .input "tracker_replace_grouped_label_with_activity" "slot"
    label := "Issue's selection in the group" },
  label (.input "tracker_replace_grouped_label_with_activity" "previous") "Previous label",
  label (.input "tracker_replace_grouped_label_with_activity" "label") "Selected label",
  { subject := .command "tracker_clear_grouped_label_with_activity"
    purpose := "Clear a label selection and record its removal." },
  label (.input "tracker_clear_grouped_label_with_activity" "slot") "Issue's selection in the group",
  label (.input "tracker_clear_grouped_label_with_activity" "previous") "Previous label",
  label (.field "tracker_item" "creator_id") "Original issue creator",
  label (.field "tracker_item" "creator_on_creation") "Creator recorded by the creation command",
  label (.input "tracker_seed_issue_creator" "item") "Retained issue",
  label (.input "tracker_seed_issue_creator" "creator") "Actor from the original creation event",
  { subject := .command "tracker_seed_issue_creator"
    purpose := "Preserve the original creator of a retained issue." },
  { subject := .command "tracker_create_issue_with_creator"
    purpose := "Create an issue with its authenticated creator." },
  label (.input "tracker_create_issue_with_creator" "root") "Tracker workspace",
  label (.input "tracker_create_issue_with_creator" "title") "Issue title",
  label (.input "tracker_create_issue_with_creator" "description") "Issue description",
  label (.input "tracker_create_issue_with_creator" "priority") "Issue priority" "priority levels",
  label (.input "tracker_create_issue_with_creator" "status") "Issue status",
  { subject := .command "tracker_create_team_issue_with_creator"
    purpose := "Create an issue with its authenticated creator." },
  label (.input "tracker_create_team_issue_with_creator" "root") "Tracker workspace",
  label (.input "tracker_create_team_issue_with_creator" "title") "Issue title",
  label (.input "tracker_create_team_issue_with_creator" "description") "Issue description",
  { subject := .input "tracker_create_team_issue_with_creator" "priority"
    label := "Issue priority"
    unit := some "priority levels" },
  label (.input "tracker_create_team_issue_with_creator" "state") "Workflow state",
  { subject := .command "tracker_create_child_issue_with_creator"
    purpose := "Create an issue with its authenticated creator." },
  label (.input "tracker_create_child_issue_with_creator" "root") "Tracker workspace",
  label (.input "tracker_create_child_issue_with_creator" "title") "Issue title",
  label (.input "tracker_create_child_issue_with_creator" "description") "Issue description",
  { subject := .input "tracker_create_child_issue_with_creator" "priority"
    label := "Issue priority"
    unit := some "priority levels" },
  label (.input "tracker_create_child_issue_with_creator" "status") "Issue status",
  label (.input "tracker_create_child_issue_with_creator" "parent") "Issue placement",
  { subject := .command "tracker_create_team_child_issue_with_creator"
    purpose := "Create an issue with its authenticated creator." },
  label (.input "tracker_create_team_child_issue_with_creator" "root") "Tracker workspace",
  label (.input "tracker_create_team_child_issue_with_creator" "title") "Issue title",
  label (.input "tracker_create_team_child_issue_with_creator" "description") "Issue description",
  { subject := .input "tracker_create_team_child_issue_with_creator" "priority"
    label := "Issue priority"
    unit := some "priority levels" },
  label (.input "tracker_create_team_child_issue_with_creator" "state") "Workflow state",
  label (.input "tracker_create_team_child_issue_with_creator" "parent") "Issue placement",
  { subject := .command "tracker_create_template_issue_with_creator"
    purpose := "Create an issue with its authenticated creator." },
  label (.input "tracker_create_template_issue_with_creator" "root") "Tracker workspace",
  label (.input "tracker_create_template_issue_with_creator" "title") "Issue title",
  label (.input "tracker_create_template_issue_with_creator" "description") "Issue description",
  { subject := .input "tracker_create_template_issue_with_creator" "priority"
    label := "Issue priority"
    unit := some "priority levels" },
  label (.input "tracker_create_template_issue_with_creator" "status") "Issue status",
  label (.input "tracker_create_template_issue_with_creator" "template") "Issue template",
  { subject := .input "tracker_create_template_issue_with_creator" "template_revision"
    label := "Revision used to draft the issue"
    unit := some "revisions" },
  { subject := .command "tracker_create_team_template_issue_with_creator"
    purpose := "Create an issue with its authenticated creator." },
  label (.input "tracker_create_team_template_issue_with_creator" "root") "Tracker workspace",
  label (.input "tracker_create_team_template_issue_with_creator" "title") "Issue title",
  label (.input "tracker_create_team_template_issue_with_creator" "description") "Issue description",
  { subject := .input "tracker_create_team_template_issue_with_creator" "priority"
    label := "Issue priority"
    unit := some "priority levels" },
  label (.input "tracker_create_team_template_issue_with_creator" "state") "Workflow state",
  label (.input "tracker_create_team_template_issue_with_creator" "template") "Issue template",
  { subject := .input "tracker_create_team_template_issue_with_creator" "template_revision"
    label := "Revision used to draft the issue"
    unit := some "revisions" },
  { subject := .command "tracker_create_template_child_issue_with_creator"
    purpose := "Create an issue with its authenticated creator." },
  label (.input "tracker_create_template_child_issue_with_creator" "root") "Tracker workspace",
  label (.input "tracker_create_template_child_issue_with_creator" "title") "Issue title",
  { subject := .input "tracker_create_template_child_issue_with_creator" "description"
    label := "Issue description" },
  { subject := .input "tracker_create_template_child_issue_with_creator" "priority"
    label := "Issue priority"
    unit := some "priority levels" },
  label (.input "tracker_create_template_child_issue_with_creator" "status") "Issue status",
  label (.input "tracker_create_template_child_issue_with_creator" "parent") "Issue placement",
  label (.input "tracker_create_template_child_issue_with_creator" "template") "Issue template",
  { subject := .input "tracker_create_template_child_issue_with_creator" "template_revision"
    label := "Revision used to draft the issue"
    unit := some "revisions" },
  { subject := .command "tracker_create_team_template_child_issue_with_creator"
    purpose := "Create an issue with its authenticated creator." },
  label (.input "tracker_create_team_template_child_issue_with_creator" "root") "Tracker workspace",
  label (.input "tracker_create_team_template_child_issue_with_creator" "title") "Issue title",
  { subject := .input "tracker_create_team_template_child_issue_with_creator" "description"
    label := "Issue description" },
  { subject := .input "tracker_create_team_template_child_issue_with_creator" "priority"
    label := "Issue priority"
    unit := some "priority levels" },
  label (.input "tracker_create_team_template_child_issue_with_creator" "state") "Workflow state",
  label (.input "tracker_create_team_template_child_issue_with_creator" "parent") "Issue placement",
  label (.input "tracker_create_team_template_child_issue_with_creator" "template") "Issue template",
  { subject := .input "tracker_create_team_template_child_issue_with_creator" "template_revision"
    label := "Revision used to draft the issue"
    unit := some "revisions" }]

/-! ## Flows -/

def flows : List Flow := [
  { id := "copy_current_cycle_date"
    name := "Read the recorded cycle date"
    sentence := "Keep the original assignment date for issue filters."
    main := false
    starts := .actor "tracker_member"
    ends := [.field "tracker_item" "cycle_added_at"]
    decisions := ["cycle_added_date_value"] }]

end Trash

end Curvier
