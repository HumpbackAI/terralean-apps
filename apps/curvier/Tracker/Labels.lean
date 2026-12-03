import Tracker.Workspace

/-!
# Comments, labels, the inbox and placements

Editing and deleting comments, team and workspace labels with each issue's label set,
notification inboxes, project placements, and issues created under a project or milestone.
-/

open Memex Memex.KernelApp Memex.KernelAppStd Memex.DerivedTypes

namespace Curvier

/-! Expressions and checks that several commands share. -/

def deletedCommentItem : Check :=
  check "deleted_comment_item" "This item has been deleted." (neg (f "i.deleted"))

def emptyComment : Check := check "empty_comment" "Enter a comment." (fieldIsNot "input.body" "")

def replyItemAllowed : Expr := either (neg (isSet (f "input.parent"))) (eq (f "p.item") (f "i.id"))

def differentReplyItem : Check :=
  check "different_reply_item" "Reply to a comment on the same item." replyItemAllowed

def nestedReply : Check :=
  check "nested_reply" "Reply to a top-level comment." (neg (isSet (f "p.parent_id")))

def deletedParentComment : Check :=
  check "deleted_parent_comment" "This comment was deleted." (neg (f "p.deleted"))

def commentAuthorOnly : Check :=
  check "comment_author_only" "Only the author can change this comment."
    (eq (f "c.author_id") (f "actor"))

def deletedComment : Check :=
  check "deleted_comment" "This comment was deleted." (neg (f "c.deleted"))

def emptyLabelName : Check :=
  check "empty_label_name" "Enter a label name." (fieldIsNot "input.name" "")

def emptyLabelColor : Check :=
  check "empty_label_color" "Enter a label color." (fieldIsNot "input.color" "")

def labelTeamAllowed : Expr := either (neg (isSet (f "input.team"))) (eq (f "t.root") (f "r.id"))

def labelTeamScope : Check :=
  check "label_team_scope" "Choose a team in this tracker." labelTeamAllowed

def deletedLabelTeam : Check :=
  check "deleted_label_team" "This team has been deleted." (neg (f "t.deleted"))

def archivedLabel : Check :=
  check "archived_label" "This label has been archived." (neg (isSet (f "l.archived_at")))

def labelGroupMoveInProgressL : Check :=
  check "label_group_move_in_progress_l"
    "Resume the label's group move before changing its catalog entry or issue selections."
    (neg (isSet (f "l.group_move")))

def foreignTrackerLabel : Check :=
  check "foreign_tracker_label" "This label belongs to another tracker."
    (eq (f "l.root") (f "i.root"))

def issueLabelTeamAllowed : Expr := either (neg (isSet (f "l.team"))) (eq (f "l.team") (f "i.team"))

def foreignTeamLabel : Check :=
  check "foreign_team_label" "Use a workspace label or a label from the issue's team."
    issueLabelTeamAllowed

def groupManagedLabel : Expr :=
  either (eq (f "l.is_group") (.lit (.bool true))) (isSet (f "l.group"))

def ungroupedLabel : Expr := neg groupManagedLabel

def groupedLabelRequiresSlot : Check :=
  check "grouped_label_requires_slot"
    "Choose this label through its group, or use an ungrouped label."
    ungroupedLabel

def placementTrackerMismatch : Check :=
  check "placement_tracker_mismatch" "Use an anchor in the item's tracker."
    (eq (f "i.root") (f "p.root"))

def directPlacementAllowed : Expr :=
  either (neg (f "input.direct")) (eq (f "i.parent_id") (f "p.id"))

def directPlacementMismatch : Check :=
  check "direct_placement_mismatch" "A direct placement must match the item's parent."
    directPlacementAllowed

def deletedPlacementAnchor : Check :=
  check "deleted_placement_anchor" "The placement anchor was deleted." (neg (f "p.deleted"))

def childIssueParentAllowed : Expr :=
  either (fieldIs "p.kind" "project") (fieldIs "p.kind" "milestone")

def invalidIssueParent : Check :=
  check "invalid_issue_parent" "Choose a project or milestone." childIssueParentAllowed

def deletedIssueParent : Check :=
  check "deleted_issue_parent" "The project or milestone was deleted." (neg (f "p.deleted"))

def wrongParentTracker : Check :=
  check "wrong_parent_tracker" "Choose a parent in this tracker." (eq (f "p.root") (f "r.id"))

namespace Labels

/-! ## Record types -/

def trackerLabel : RecordType where
  id := "tracker_label"
  fields := [ref "root" "tracker_root", ref "team" "tracker_team" false, fld "name" .str true,
    fld "color" .str true, fld "description" .markdown true, fld "position" .int true,
    fld "legacy_revision" .int true, fld "created_at" .timestamp true,
    fld "updated_at" .timestamp true, fld "archived_at" .timestamp,
    { id := "issues", kind := .link, reference := some "tracker_item" }, fld "is_group" .bool,
    ref "group" "tracker_label" false, ref "group_move" "tracker_label_group_move" false]

def trackerLabelSet : RecordType where
  id := "tracker_label_set"
  fields := [ref "item" "tracker_item", fld "item_id" .uuid true, fld "tick" .int true]
  uniques := [["item"], ["item_id"]]
  queryable := ["item_id"]

def trackerLabelReceipt : RecordType where
  id := "tracker_label_receipt"
  fields := [ref "item" "tracker_item", fld "data" .text true]

def trackerPlacement : RecordType where
  id := "tracker_placement"
  fields := [ref "item" "tracker_item", ref "anchor" "tracker_item", fld "position" .int true,
    fld "direct" .bool true, fld "retired" .bool]
  uniques := [["anchor", "item"]]
  queryable := ["item"]

def trackerInbox : RecordType where
  id := "tracker_inbox"
  fields := [ref "root" "tracker_root", fld "recipient" .uuid true, fld "operator" .uuid true,
    fld "unread_count" .int true]
  uniques := [["recipient"]]
  queryable := ["root", "recipient", "operator"]

def trackerInboxEntry : RecordType where
  id := "tracker_inbox_entry"
  fields := [ref "inbox" "tracker_inbox", ref "item" "tracker_item", fld "inbox_id" .uuid true,
    fld "item_id" .uuid true, fld "entry" .uuid true, fld "actor_id" .uuid true,
    fld "event_sequence" .int true, fld "kinds" .text true, fld "details" .text true,
    fld "source" .str true, fld "occurred_at" .timestamp true, fld "read_at" .timestamp,
    fld "archived_at" .timestamp, fld "visible" .bool true, fld "kind_comment" .bool,
    fld "kind_status" .bool, fld "kind_priority" .bool, fld "kind_team" .bool,
    fld "kind_content" .bool, fld "kind_assignment" .bool]
  uniques := [["entry"]]
  queryable := ["entry", "inbox_id", "item_id", "event_sequence", "visible", "read_at",
    "archived_at", "kind_comment", "kind_status", "kind_priority", "kind_team", "kind_content",
    "kind_assignment"]

def types : List RecordType := [
  trackerLabel, trackerLabelSet, trackerLabelReceipt, trackerPlacement, trackerInbox,
  trackerInboxEntry]

/-! ## Counts -/

def rollups : List RelationRollup := [
  rollup "tracker_inbox_unread_count" "tracker_inbox" "unread_count" "tracker_inbox_entry" "inbox"
    .count
    (filter := some (both (f "visible")
        (both (neg (isSet (f "archived_at"))) (neg (isSet (f "read_at"))))))]

/-! ## Commands -/

def trackerAddComment : Command where
  name := "tracker_add_comment"
  params := [refParam "item" "tracker_item", param "body" .markdown,
    refParam "parent" "tracker_comment" false]
  bindings := [bindInput "i" "tracker_item" "item",
    bindInput "p" "tracker_comment" "parent" (optional := true)]
  checks := [deletedCommentItem, emptyComment, differentReplyItem, nestedReply,
    deletedParentComment]
  effects := [
    .create "c" "tracker_comment" [("item", f "i.id"), ("body", f "input.body"),
      ("parent_id", f "p.id"), ("author_id", f "actor"), ("position", f "now"),
      ("legacy_revision", int 1), ("created_at", f "now"), ("updated_at", f "now"),
      ("deleted", .lit (.bool false))]]

def trackerEditComment : Command where
  name := "tracker_edit_comment"
  params := [refParam "comment" "tracker_comment", param "body" .markdown]
  bindings := [bindInput "c" "tracker_comment" "comment", bindField "i" "tracker_item" "c" "item"]
  checks := [deletedCommentItem, commentAuthorOnly, deletedComment, emptyComment]
  effects := [
    .update "c" [("body", f "input.body"), ("edited_at", f "now"), ("updated_at", f "now")]]

def trackerDeleteComment : Command where
  name := "tracker_delete_comment"
  params := [refParam "comment" "tracker_comment"]
  bindings := [bindInput "c" "tracker_comment" "comment", bindField "i" "tracker_item" "c" "item"]
  checks := [deletedCommentItem, commentAuthorOnly, deletedComment]
  effects := [
    .update "c" [("body", .lit .none), ("deleted", .lit (.bool true)), ("deleted_at", f "now"),
      ("updated_at", f "now")]]

def trackerCreateLabel : Command where
  name := "tracker_create_label"
  params := [refParam "root" "tracker_root", refParam "team" "tracker_team" false,
    param "name" .str, param "color" .str, param "description" .markdown]
  bindings := [bindInput "r" "tracker_root" "root",
    bindInput "t" "tracker_team" "team" (optional := true)]
  checks := [emptyLabelName, emptyLabelColor, labelTeamScope, deletedLabelTeam]
  effects := [
    .create "l" "tracker_label" [("root", f "r.id"), ("team", f "t.id"), ("position", f "now"),
      ("legacy_revision", int 1), ("created_at", f "now"), ("updated_at", f "now"),
      ("name", f "input.name"), ("color", f "input.color"), ("description", f "input.description")]]

def trackerEditLabel : Command where
  name := "tracker_edit_label"
  params := [refParam "label" "tracker_label", param "name" .str false, param "color" .str false,
    param "description" .markdown false]
  bindings := [bindInput "l" "tracker_label" "label"]
  checks := [emptyLabelName, emptyLabelColor, archivedLabel, labelGroupMoveInProgressL]
  effects := [
    .update "l" [("name", .ite (isSet (f "input.name")) (f "input.name") (f "l.name")),
      ("color", .ite (isSet (f "input.color")) (f "input.color") (f "l.color")),
      ("description", .ite (isSet (f "input.description")) (f "input.description")
          (f "l.description")),
      ("updated_at", f "now")]]

def trackerArchiveLabel : Command where
  name := "tracker_archive_label"
  params := [refParam "label" "tracker_label"]
  bindings := [bindInput "l" "tracker_label" "label"]
  checks := [archivedLabel, labelGroupMoveInProgressL]
  effects := [.update "l" [("archived_at", f "now"), ("updated_at", f "now")]]

def trackerStartLabels : Command where
  name := "tracker_start_labels"
  params := [refParam "item" "tracker_item"]
  bindings := [bindInput "i" "tracker_item" "item"]
  checks := [notAnActiveIssue]
  effects := [
    .create "s" "tracker_label_set" [("item", f "i.id"), ("item_id", f "i.id"), ("tick", int 0)]]

def trackerTouchLabels : Command where
  name := "tracker_touch_labels"
  params := [refParam "set" "tracker_label_set"]
  bindings := [bindInput "s" "tracker_label_set" "set", bindField "i" "tracker_item" "s" "item"]
  checks := [notAnActiveIssue]
  effects := [.update "s" [("tick", plus "s.tick" (int 1))]]

def trackerApplyLabel : Command where
  name := "tracker_apply_label"
  params := [refParam "item" "tracker_item", refParam "label" "tracker_label"]
  bindings := [bindInput "i" "tracker_item" "item", bindInput "l" "tracker_label" "label"]
  checks := [notAnActiveIssue, foreignTrackerLabel, foreignTeamLabel, archivedLabel,
    groupedLabelRequiresSlot, labelGroupMoveInProgressL]
  effects := [.addLink "i" "labels" (f "l.id"), .addLink "l" "issues" (f "i.id")]

def trackerRemoveLabel : Command where
  name := "tracker_remove_label"
  params := [refParam "item" "tracker_item", refParam "label" "tracker_label"]
  bindings := [bindInput "i" "tracker_item" "item", bindInput "l" "tracker_label" "label"]
  checks := [notAnActiveIssue, foreignTrackerLabel, foreignTeamLabel, groupedLabelRequiresSlot,
    labelGroupMoveInProgressL]
  effects := [.removeLink "i" "labels" (f "l.id"), .removeLink "l" "issues" (f "i.id")]

def trackerRecordLabelReceipt : Command where
  name := "tracker_record_label_receipt"
  params := [refParam "item" "tracker_item", param "data" .text]
  bindings := [bindInput "i" "tracker_item" "item"]
  checks := [notAnActiveIssue]
  effects := [
    .create "receipt" "tracker_label_receipt" [("item", f "i.id"), ("data", f "input.data")]]

def trackerSeedInbox : Command where
  name := "tracker_seed_inbox"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", param "recipient" .uuid, param "operator" .uuid]
  bindings := [bindInput "r" "tracker_root" "root"]
  effects := [
    .create "b" "tracker_inbox" [("root", f "r.id"), ("recipient", f "input.recipient"),
      ("operator", f "input.operator")]]

def trackerSeedInboxEntry : Command where
  name := "tracker_seed_inbox_entry"
  roles := ["owner"]
  params := [refParam "inbox" "tracker_inbox", refParam "item" "tracker_item", param "entry" .uuid,
    param "actor_id" .uuid, param "event_sequence" .int, param "kinds" .text, param "details" .text,
    param "source" .str, param "occurred_at" .timestamp, param "read_at" .timestamp false,
    param "archived_at" .timestamp false, param "kind_comment" .bool false,
    param "kind_status" .bool false, param "kind_priority" .bool false,
    param "kind_team" .bool false, param "kind_content" .bool false,
    param "kind_assignment" .bool false]
  bindings := [bindInput "b" "tracker_inbox" "inbox", bindInput "i" "tracker_item" "item"]
  checks := [
    check "notification_tracker_mismatch" "Choose an item in the notification's tracker."
      (eq (f "b.root") (f "i.root"))]
  effects := [
    .create "n" "tracker_inbox_entry" [("inbox", f "b.id"), ("inbox_id", f "b.id"),
      ("item", f "i.id"), ("item_id", f "i.id"), ("visible", neg (f "i.deleted")),
      ("entry", f "input.entry"), ("actor_id", f "input.actor_id"),
      ("event_sequence", f "input.event_sequence"), ("kinds", f "input.kinds"),
      ("details", f "input.details"), ("source", f "input.source"),
      ("occurred_at", f "input.occurred_at"), ("read_at", f "input.read_at"),
      ("archived_at", f "input.archived_at"), ("kind_comment", f "input.kind_comment"),
      ("kind_status", f "input.kind_status"), ("kind_priority", f "input.kind_priority"),
      ("kind_team", f "input.kind_team"), ("kind_content", f "input.kind_content"),
      ("kind_assignment", f "input.kind_assignment")]]

def trackerEditInboxEntry : Command where
  name := "tracker_edit_inbox_entry"
  params := [refParam "entry" "tracker_inbox_entry", param "read" .bool false,
    param "archived" .bool false]
  bindings := [bindInput "n" "tracker_inbox_entry" "entry",
    bindField "b" "tracker_inbox" "n" "inbox", bindField "i" "tracker_item" "n" "item"]
  checks := [
    check "inbox_recipient_only" "Only the recipient can change this notification."
      (eq (f "b.operator") (f "actor")),
    check "deleted_notification_item" "This notification's item has been deleted."
      (neg (f "i.deleted"))]
  effects := [
    .update "n" [
      ("read_at", .ite (neg (isSet (f "input.read"))) (f "n.read_at")
          (.ite (neg (f "input.read")) (.lit .none)
            (.ite (isSet (f "n.read_at")) (f "n.read_at") (f "now")))),
      ("archived_at", .ite (neg (isSet (f "input.archived"))) (f "n.archived_at")
          (.ite (neg (f "input.archived")) (.lit .none)
            (.ite (isSet (f "n.archived_at")) (f "n.archived_at") (f "now"))))]]

def trackerSeedPlacement : Command where
  name := "tracker_seed_placement"
  roles := ["owner"]
  params := [refParam "item" "tracker_item", refParam "anchor" "tracker_item", param "direct" .bool]
  bindings := [bindInput "i" "tracker_item" "item", bindInput "p" "tracker_item" "anchor"]
  checks := [placementTrackerMismatch,
    check "self_placement" "Choose a different item for the placement anchor."
      (neg (eq (f "i.id") (f "p.id"))),
    directPlacementMismatch,
    check "deleted_placement_item" "The placement item was deleted." (neg (f "i.deleted")),
    deletedPlacementAnchor]
  effects := [
    .create "edge" "tracker_placement" [("item", f "i.id"), ("anchor", f "p.id"),
      ("position", f "i.position"), ("direct", f "input.direct")]]

def trackerAddInheritedProjectPlacement : Command where
  name := "tracker_add_inherited_project_placement"
  params := [refParam "item" "tracker_item", refParam "milestone" "tracker_item",
    refParam "project" "tracker_item"]
  bindings := [bindInput "i" "tracker_item" "item", bindInput "m" "tracker_item" "milestone",
    bindInput "p" "tracker_item" "project"]
  checks := [notAnActiveIssue,
    check "invalid_placement_milestone" "Choose a milestone." (fieldIs "m.kind" "milestone"),
    check "invalid_placement_project" "Choose a project." (fieldIs "p.kind" "project"),
    check "invalid_item_milestone" "The issue must belong to this milestone."
      (eq (f "i.parent_id") (f "m.id")),
    check "invalid_milestone_project" "The milestone must belong to this project."
      (eq (f "m.parent_id") (f "p.id")),
    check "placement_tracker_mismatch" "Choose a milestone in the issue's tracker."
      (eq (f "i.root") (f "m.root")),
    check "project_tracker_mismatch" "Choose a project in the issue's tracker."
      (eq (f "i.root") (f "p.root")),
    check "deleted_placement_milestone" "The milestone was deleted." (neg (f "m.deleted")),
    check "deleted_placement_project" "The project was deleted." (neg (f "p.deleted"))]
  effects := [
    .create "edge" "tracker_placement" [("item", f "i.id"), ("anchor", f "p.id"),
      ("position", f "i.position"), ("direct", .lit (.bool false))]]

def trackerCreateChildIssue : Command where
  name := "tracker_create_child_issue"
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
      ("parent_id", f "p.id")],
    .create "edge" "tracker_placement" [("item", f "i.id"), ("anchor", f "p.id"),
      ("position", f "r.next_position"), ("direct", .lit (.bool true))]]

def trackerCreateTeamChildIssue : Command where
  name := "tracker_create_team_child_issue"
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
      ("state", f "s.id"), ("status", f "s.status"), ("parent_id", f "p.id")],
    .create "edge" "tracker_placement" [("item", f "i.id"), ("anchor", f "p.id"),
      ("position", f "r.next_position"), ("direct", .lit (.bool true))]]

def commands : List Command := [
  trackerAddComment, trackerEditComment, trackerDeleteComment, trackerCreateLabel,
  trackerEditLabel, trackerArchiveLabel, trackerStartLabels, trackerTouchLabels, trackerApplyLabel,
  trackerRemoveLabel, trackerRecordLabelReceipt, trackerSeedInbox, trackerSeedInboxEntry,
  trackerEditInboxEntry, trackerSeedPlacement, trackerAddInheritedProjectPlacement,
  trackerCreateChildIssue, trackerCreateTeamChildIssue]

/-! ## Views -/

def trackerIssuesUpdatedView : View where
  name := "tracker_issues_updated"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (neg (f "member.deleted")) (fieldIs "member.kind" "issue")
  reason := str "issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerTeamIssuesUpdatedView : View where
  name := "tracker_team_issues_updated"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (neg (f "member.deleted")) (fieldIs "member.kind" "issue")
  reason := str "issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerStateIssuesUpdatedView : View where
  name := "tracker_state_issues_updated"
  root := "tracker_state"
  member := "tracker_item"
  relation := "state"
  select := both (neg (f "member.deleted")) (fieldIs "member.kind" "issue")
  reason := str "issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerPlacementsView : View where
  name := "tracker_placements"
  root := "tracker_item"
  member := "tracker_placement"
  relation := "anchor"
  reason := str "placement"
  sort := [{ field := "position" }]

def trackerDirectPlacementsView : View where
  name := "tracker_direct_placements"
  root := "tracker_item"
  member := "tracker_placement"
  relation := "anchor"
  select := f "member.direct"
  reason := str "placement"
  sort := [{ field := "position" }]

def trackerInboxActiveView : View where
  name := "tracker_inbox_active"
  root := "tracker_inbox"
  member := "tracker_inbox_entry"
  relation := "inbox"
  select := both (f "member.visible")
    (both (neg (isSet (f "member.archived_at"))) (.lit (.bool true)))
  reason := str "notification"
  sort := [{ field := "event_sequence", descending := true }]

def trackerInboxUnreadView : View where
  name := "tracker_inbox_unread"
  root := "tracker_inbox"
  member := "tracker_inbox_entry"
  relation := "inbox"
  select := both (f "member.visible")
    (both (neg (isSet (f "member.archived_at"))) (neg (isSet (f "member.read_at"))))
  reason := str "notification"
  sort := [{ field := "event_sequence", descending := true }]

def trackerInboxArchivedView : View where
  name := "tracker_inbox_archived"
  root := "tracker_inbox"
  member := "tracker_inbox_entry"
  relation := "inbox"
  select := both (f "member.visible") (both (isSet (f "member.archived_at")) (.lit (.bool true)))
  reason := str "notification"
  sort := [{ field := "event_sequence", descending := true }]

def trackerInboxArchivedUnreadView : View where
  name := "tracker_inbox_archived_unread"
  root := "tracker_inbox"
  member := "tracker_inbox_entry"
  relation := "inbox"
  select := both (f "member.visible")
    (both (isSet (f "member.archived_at")) (neg (isSet (f "member.read_at"))))
  reason := str "notification"
  sort := [{ field := "event_sequence", descending := true }]

def trackerLabelsView : View where
  name := "tracker_labels"
  root := "tracker_root"
  member := "tracker_label"
  relation := "root"
  select := neg (isSet (f "member.archived_at"))
  reason := str "label"
  sort := [{ field := "position" }]

def trackerAllLabelsView : View where
  name := "tracker_all_labels"
  root := "tracker_root"
  member := "tracker_label"
  relation := "root"
  reason := str "label"
  sort := [{ field := "position" }]

def trackerIssueLabelSetView : View where
  name := "tracker_issue_label_set"
  root := "tracker_item"
  member := "tracker_label_set"
  relation := "item"
  reason := str "label set"

def trackerIssueLabelsView : View where
  name := "tracker_issue_labels"
  root := "tracker_item"
  member := "tracker_label"
  relation := "issues"
  reason := str "label"

def trackerLabelledIssuesView : View where
  name := "tracker_labelled_issues"
  root := "tracker_label"
  member := "tracker_item"
  relation := "labels"
  select := both (neg (f "member.deleted")) (fieldIs "member.kind" "issue")
  reason := str "issue"

def views : List View := [
  trackerIssuesUpdatedView, trackerTeamIssuesUpdatedView, trackerStateIssuesUpdatedView,
  trackerPlacementsView, trackerDirectPlacementsView, trackerInboxActiveView,
  trackerInboxUnreadView, trackerInboxArchivedView, trackerInboxArchivedUnreadView,
  trackerLabelsView, trackerAllLabelsView, trackerIssueLabelSetView, trackerIssueLabelsView,
  trackerLabelledIssuesView]

/-! ## Conditions -/

def conditions : List Condition := [
  { id := "reply_item_allowed"
    meaning := "A reply belongs to the same item as its parent comment."
    holds := .expr replyItemAllowed
    examples := [{ env := [], holds := true },
        { env := [("input.parent", .str "P"), ("p.item", .str "A"), ("i.id", .str "B")]
          holds := false }] },
  { id := "label_team_allowed"
    meaning := "A team label belongs to a team in this tracker."
    holds := .expr labelTeamAllowed
    examples := [{ env := [], holds := true },
        { env := [("input.team", .str "T"), ("t.root", .str "A"), ("r.id", .str "B")]
          holds := false }] },
  { id := "issue_label_team_allowed"
    meaning := "The label is workspace-wide or belongs to the issue's team."
    holds := .expr issueLabelTeamAllowed
    examples := [{ env := [], holds := true },
        { env := [("l.team", .str "A"), ("i.team", .str "B")], holds := false }] },
  { id := "direct_placement_allowed"
    meaning := "An inherited placement can differ from the item's direct parent."
    holds := .expr directPlacementAllowed
    examples := [{ env := [("input.direct", .bool false)], holds := true },
        { env := [("input.direct", .bool true), ("i.parent_id", .str "A"), ("p.id", .str "B")]
          holds := false }] },
  { id := "child_issue_parent_allowed"
    meaning := "A project or milestone can directly contain an issue."
    holds := .expr childIssueParentAllowed
    examples := [{ env := [("p.kind", .str "project")], holds := true },
        { env := [("p.kind", .str "issue")], holds := false }] },
  { id := "name_supplied"
    meaning := "A label name value is present when the caller provides any text, including empty text."
    holds := .expr (isSet (f "input.name"))
    examples := [{ env := [("input.name", .str "Documentation")], holds := true },
        { env := [], holds := false }]
    question := "Did the caller provide a label name value, counting empty text as provided?" },
  { id := "color_supplied"
    meaning := "A label color value is present when the caller provides any text, including empty text."
    holds := .expr (isSet (f "input.color"))
    examples := [{ env := [("input.color", .str "#AABBCC")], holds := true },
        { env := [], holds := false }]
    question := "Did the caller provide a label color value, counting empty text as provided?" },
  { id := "inbox_read_missing"
    meaning := "The request omits the read flag."
    holds := .expr (neg (isSet (f "input.read")))
    examples := [{ env := [], holds := true },
        { env := [("input.read", .bool true)], holds := false }]
    question := "Is the read flag absent from the request?" },
  { id := "inbox_read_clear"
    meaning := "A false or absent read flag satisfies this condition."
    holds := .expr (neg (f "input.read"))
    examples := [{ env := [("input.read", .bool false)], holds := true },
        { env := [("input.read", .bool true)], holds := false }]
    question := "Is the read flag false or absent?" },
  { id := "inbox_read_already_set"
    meaning := "The notification already has the read timestamp."
    holds := .expr (isSet (f "n.read_at"))
    examples := [{ env := [("n.read_at", .int 1)], holds := true }, { env := [], holds := false }]
    question := "Does the notification already have the read timestamp?" },
  { id := "inbox_archived_missing"
    meaning := "The request omits the archive flag."
    holds := .expr (neg (isSet (f "input.archived")))
    examples := [{ env := [], holds := true },
        { env := [("input.archived", .bool true)], holds := false }]
    question := "Is the archive flag absent from the request?" },
  { id := "inbox_archived_clear"
    meaning := "A false or absent archive flag satisfies this condition."
    holds := .expr (neg (f "input.archived"))
    examples := [{ env := [("input.archived", .bool false)], holds := true },
        { env := [("input.archived", .bool true)], holds := false }]
    question := "Is the archive flag false or absent?" },
  { id := "inbox_archived_already_set"
    meaning := "The notification already has the archived timestamp."
    holds := .expr (isSet (f "n.archived_at"))
    examples := [{ env := [("n.archived_at", .int 1)], holds := true },
        { env := [], holds := false }]
    question := "Does the notification already have the archived timestamp?" }]

/-! ## Decisions -/

def decisions : List AppDecision := [
  { id := "tracker_edit_label_name"
    question := "Which label name should the label store?"
    purpose := "This choice selects a supplied label name even when empty, and the command independently rejects empty names."
    command := "tracker_edit_label"
    decides := .value "l" "name"
    outcomes := [
        { name := "Use the supplied label name"
          when := .cond "name_supplied"
          value := some (f "input.name") }]
    otherwise := { name := "Keep the current label name", value := some (f "l.name") } },
  { id := "tracker_edit_label_color"
    question := "Which label color should the label store?"
    purpose := "This choice selects a supplied label color even when empty, and the command independently rejects empty colors."
    command := "tracker_edit_label"
    decides := .value "l" "color"
    outcomes := [
        { name := "Use the supplied label color"
          when := .cond "color_supplied"
          value := some (f "input.color") }]
    otherwise := { name := "Keep the current label color", value := some (f "l.color") } },
  { id := "tracker_edit_label_description"
    question := "Which label description should the label store?"
    purpose := "A supplied empty description clears the existing text, and omitting the description keeps the existing text."
    command := "tracker_edit_label"
    decides := .value "l" "description"
    outcomes := [
        { name := "Use the supplied label description"
          when := .cond "description_supplied"
          value := some (f "input.description") }]
    otherwise := { name := "Keep the current label description", value := some (f "l.description") } },
  { id := "tracker_edit_inbox_entry_read_at"
    question := "What timestamp should the notification store for read state?"
    purpose := "Omitting the flag keeps its timestamp, false clears it, and true preserves an existing timestamp or records the current time."
    command := "tracker_edit_inbox_entry"
    decides := .value "n" "read_at"
    outcomes := [
        { name := "Leave the timestamp unchanged"
          when := .cond "inbox_read_missing"
          value := some (f "n.read_at") },
        { name := "Clear the timestamp"
          when := .cond "inbox_read_clear"
          value := some (.lit .none) },
        { name := "Keep the original timestamp"
          when := .cond "inbox_read_already_set"
          value := some (f "n.read_at") }]
    otherwise := { name := "Record the current time", value := some (f "now") } },
  { id := "tracker_edit_inbox_entry_archived_at"
    question := "What timestamp should the notification store for archived state?"
    purpose := "Omitting the flag keeps its timestamp, false clears it, and true preserves an existing timestamp or records the current time."
    command := "tracker_edit_inbox_entry"
    decides := .value "n" "archived_at"
    outcomes := [
        { name := "Leave the timestamp unchanged"
          when := .cond "inbox_archived_missing"
          value := some (f "n.archived_at") },
        { name := "Clear the timestamp"
          when := .cond "inbox_archived_clear"
          value := some (.lit .none) },
        { name := "Keep the original timestamp"
          when := .cond "inbox_archived_already_set"
          value := some (f "n.archived_at") }]
    otherwise := { name := "Record the current time", value := some (f "now") } },
  { id := "tracker_create_child_issue_description"
    question := "Which description should the issue store?"
    purpose := "Allow the caller to set the issue description when supplied."
    command := "tracker_create_child_issue"
    decides := .value "i" "description"
    outcomes := [
        { name := "Use supplied description"
          when := .cond "description_supplied"
          value := some (f "input.description") }]
    otherwise := { name := "Start with an empty description", value := some (str "") } },
  { id := "tracker_create_child_issue_priority"
    question := "Which priority should the issue store?"
    purpose := "Allow the caller to set the issue priority when supplied."
    command := "tracker_create_child_issue"
    decides := .value "i" "priority"
    outcomes := [
        { name := "Use supplied priority"
          when := .cond "priority_supplied"
          value := some (f "input.priority") }]
    otherwise := { name := "Start with no priority", value := some (int 0) } },
  { id := "tracker_create_child_issue_status"
    question := "Which status should the issue store?"
    purpose := "Allow the caller to set the issue status when supplied."
    command := "tracker_create_child_issue"
    decides := .value "i" "status"
    outcomes := [
        { name := "Use supplied status"
          when := .cond "status_supplied"
          value := some (f "input.status") }]
    otherwise := { name := "Start in the backlog", value := some (str "backlog") } },
  { id := "tracker_create_team_child_issue_description"
    question := "Which description should the issue store?"
    purpose := "Allow the caller to set the issue description when supplied."
    command := "tracker_create_team_child_issue"
    decides := .value "i" "description"
    outcomes := [
        { name := "Use supplied description"
          when := .cond "description_supplied"
          value := some (f "input.description") }]
    otherwise := { name := "Start with an empty description", value := some (str "") } },
  { id := "tracker_create_team_child_issue_priority"
    question := "Which priority should the issue store?"
    purpose := "Allow the caller to set the issue priority when supplied."
    command := "tracker_create_team_child_issue"
    decides := .value "i" "priority"
    outcomes := [
        { name := "Use supplied priority"
          when := .cond "priority_supplied"
          value := some (f "input.priority") }]
    otherwise := { name := "Start with no priority", value := some (int 0) } }]

/-! ## Labels and purposes -/

def notes : List Note := [
  label (.field "tracker_label" "name") "Label name",
  label (.field "tracker_label" "color") "Label color",
  label (.field "tracker_label" "description") "Label description",
  label (.field "tracker_item" "labels") "Issue labels",
  label (.field "tracker_label" "issues") "Issues using this label",
  label (.field "tracker_label" "root") "Tracker",
  label (.field "tracker_label" "team") "Label's team",
  label (.field "tracker_label" "position") "Label position" "positions",
  label (.field "tracker_label" "legacy_revision") "Original label revision" "revisions",
  label (.field "tracker_label" "created_at") "Created at" "microseconds",
  label (.field "tracker_label" "updated_at") "Updated at" "microseconds",
  label (.field "tracker_label" "archived_at") "Archived at" "microseconds",
  label (.field "tracker_label_set" "item") "Labelled issue",
  label (.field "tracker_label_set" "item_id") "Labelled issue identifier",
  label (.field "tracker_label_set" "tick") "Label set changes" "changes",
  label (.field "tracker_label_receipt" "item") "Labelled issue",
  label (.field "tracker_label_receipt" "data") "Receipt snapshot",
  label (.field "tracker_inbox" "root") "Tracker",
  label (.field "tracker_inbox" "recipient") "Original recipient identifier",
  label (.field "tracker_inbox" "operator") "Recipient account authorized to operate this Inbox",
  label (.field "tracker_inbox" "unread_count") "Unread notifications" "notifications",
  label (.field "tracker_inbox_entry" "inbox_id") "Inbox identifier",
  label (.field "tracker_inbox_entry" "item_id") "Notification item identifier",
  label (.field "tracker_inbox_entry" "visible") "Notification item remains visible",
  label (.field "tracker_placement" "item") "Child item",
  label (.field "tracker_placement" "anchor") "Containing item",
  label (.field "tracker_placement" "position") "Child position" "positions",
  label (.field "tracker_placement" "direct") "Placement is direct",
  label (.field "tracker_inbox_entry" "kind_comment") "Includes comment changes",
  label (.field "tracker_inbox_entry" "kind_status") "Includes status changes",
  label (.field "tracker_inbox_entry" "kind_priority") "Includes priority changes",
  label (.field "tracker_inbox_entry" "kind_team") "Includes team changes",
  label (.field "tracker_inbox_entry" "kind_content") "Includes content changes",
  label (.field "tracker_inbox_entry" "kind_assignment") "Includes assignment changes",
  label (.field "tracker_inbox_entry" "inbox") "Recipient's Inbox",
  label (.field "tracker_inbox_entry" "item") "Notification item",
  label (.field "tracker_inbox_entry" "entry") "Original notification identifier",
  label (.field "tracker_inbox_entry" "actor_id") "Actor identifier",
  label (.field "tracker_inbox_entry" "event_sequence") "Original event sequence" "events",
  label (.field "tracker_inbox_entry" "kinds") "Notification kinds as JSON",
  label (.field "tracker_inbox_entry" "details") "Notification details as JSON",
  label (.field "tracker_inbox_entry" "source") "Notification source",
  label (.field "tracker_inbox_entry" "occurred_at") "Occurred at" "microseconds",
  label (.field "tracker_inbox_entry" "read_at") "Read at" "microseconds",
  label (.field "tracker_inbox_entry" "archived_at") "Archived at" "microseconds",
  label (.input "tracker_create_label" "name") "Label name",
  label (.input "tracker_create_label" "color") "Label color",
  label (.input "tracker_create_label" "description") "Label description",
  label (.input "tracker_edit_label" "name") "Label name",
  label (.input "tracker_edit_label" "color") "Label color",
  label (.input "tracker_edit_label" "description") "Label description",
  label (.input "tracker_seed_inbox_entry" "kind_comment") "Includes comment changes",
  label (.input "tracker_seed_inbox_entry" "kind_status") "Includes status changes",
  label (.input "tracker_seed_inbox_entry" "kind_priority") "Includes priority changes",
  label (.input "tracker_seed_inbox_entry" "kind_team") "Includes team changes",
  label (.input "tracker_seed_inbox_entry" "kind_content") "Includes content changes",
  label (.input "tracker_seed_inbox_entry" "kind_assignment") "Includes assignment changes",
  label (.input "tracker_seed_inbox_entry" "inbox") "Recipient's Inbox",
  label (.input "tracker_seed_inbox_entry" "item") "Notification item",
  label (.input "tracker_seed_inbox_entry" "entry") "Original notification identifier",
  label (.input "tracker_seed_inbox_entry" "actor_id") "Actor identifier",
  label (.input "tracker_seed_inbox_entry" "event_sequence") "Original event sequence" "events",
  label (.input "tracker_seed_inbox_entry" "kinds") "Notification kinds as JSON",
  label (.input "tracker_seed_inbox_entry" "details") "Notification details as JSON",
  label (.input "tracker_seed_inbox_entry" "source") "Notification source",
  label (.input "tracker_seed_inbox_entry" "occurred_at") "Occurred at" "microseconds",
  label (.input "tracker_seed_inbox_entry" "read_at") "Read at" "microseconds",
  label (.input "tracker_seed_inbox_entry" "archived_at") "Archived at" "microseconds",
  label (.input "tracker_apply_label" "item") "Issue",
  label (.input "tracker_apply_label" "label") "Label",
  label (.input "tracker_remove_label" "item") "Issue",
  label (.input "tracker_remove_label" "label") "Label",
  label (.input "tracker_create_child_issue" "root") "Tracker",
  label (.input "tracker_create_child_issue" "title") "Issue title",
  label (.input "tracker_create_child_issue" "description") "Issue description",
  label (.input "tracker_create_child_issue" "priority") "Issue priority" "priority levels",
  label (.input "tracker_create_team_child_issue" "root") "Tracker",
  label (.input "tracker_create_team_child_issue" "title") "Issue title",
  label (.input "tracker_create_team_child_issue" "description") "Issue description",
  label (.input "tracker_create_team_child_issue" "priority") "Issue priority" "priority levels",
  label (.input "tracker_add_comment" "item") "Discussion item",
  label (.input "tracker_add_comment" "body") "Comment text",
  label (.input "tracker_add_comment" "parent") "Parent comment",
  label (.input "tracker_edit_comment" "comment") "Comment",
  label (.input "tracker_edit_comment" "body") "Comment text",
  label (.input "tracker_delete_comment" "comment") "Comment",
  label (.input "tracker_create_label" "root") "Tracker",
  label (.input "tracker_create_label" "team") "Label's team",
  label (.input "tracker_edit_label" "label") "Label",
  label (.input "tracker_archive_label" "label") "Label",
  label (.input "tracker_start_labels" "item") "Issue",
  label (.input "tracker_touch_labels" "set") "Issue label set",
  label (.input "tracker_record_label_receipt" "item") "Labelled issue",
  label (.input "tracker_record_label_receipt" "data") "Receipt snapshot",
  label (.input "tracker_seed_inbox" "root") "Tracker",
  label (.input "tracker_seed_inbox" "recipient") "Original recipient identifier",
  { subject := .input "tracker_seed_inbox" "operator"
    label := "Recipient account authorized to operate this Inbox" },
  label (.input "tracker_edit_inbox_entry" "entry") "Notification",
  label (.input "tracker_edit_inbox_entry" "read") "Mark read",
  label (.input "tracker_edit_inbox_entry" "archived") "Archive notification",
  label (.input "tracker_seed_placement" "item") "Child item",
  label (.input "tracker_seed_placement" "anchor") "Containing item",
  label (.input "tracker_seed_placement" "direct") "Placement is direct",
  label (.input "tracker_add_inherited_project_placement" "item") "Issue",
  label (.input "tracker_add_inherited_project_placement" "milestone") "Issue's milestone",
  label (.input "tracker_add_inherited_project_placement" "project") "Milestone's project",
  label (.input "tracker_create_child_issue" "status") "Issue status",
  label (.input "tracker_create_child_issue" "parent") "Parent project or milestone",
  label (.input "tracker_create_team_child_issue" "state") "Workflow state",
  label (.input "tracker_create_team_child_issue" "parent") "Parent project or milestone",
  purpose (.command "tracker_add_comment") "Post a comment or reply on an active planning item.",
  purpose (.command "tracker_edit_comment") "Allow the author to revise a comment.",
  { subject := .command "tracker_delete_comment"
    purpose := "Clear the author's deleted comment while retaining a placeholder for replies." },
  purpose (.command "tracker_create_label") "Create a label for the tracker or one of its teams.",
  purpose (.command "tracker_edit_label") "Edit a label's name, color, or description.",
  purpose (.command "tracker_archive_label") "Retire a label from the ordinary issue catalog.",
  purpose (.command "tracker_start_labels") "Start the revision sequence for labels on this issue.",
  { subject := .command "tracker_touch_labels"
    purpose := "Advance the label set revision for one atomic issue update." },
  purpose (.command "tracker_apply_label") "Assign a label available to the issue's team.",
  purpose (.command "tracker_remove_label") "Remove one label from the issue.",
  { subject := .command "tracker_record_label_receipt"
    purpose := "Keep the final label list available for an exact retry." },
  purpose (.command "tracker_seed_inbox") "Restore the captured recipient's Inbox.",
  { subject := .command "tracker_seed_inbox_entry"
    purpose := "Restore the original notification and its recipient state." },
  { subject := .command "tracker_edit_inbox_entry"
    purpose := "Change whether the recipient has read or archived this notification." },
  purpose (.command "tracker_seed_placement") "Restore a direct or inherited captured placement.",
  { subject := .command "tracker_add_inherited_project_placement"
    purpose := "Record the issue's project from its milestone." },
  { subject := .command "tracker_create_child_issue"
    purpose := "Create a teamless issue directly in a project or milestone." },
  { subject := .command "tracker_create_team_child_issue"
    purpose := "Create a numbered issue directly in a project or milestone." },
  { subject := .total "tracker_inbox" "unread_count"
    purpose := "Count visible unread notifications that have not been archived." },
  { subject := .view "tracker_issues_updated"
    purpose := "Read active workspace issues with the most recently updated first." },
  { subject := .view "tracker_team_issues_updated"
    purpose := "Read active team issues with the most recently updated first." },
  { subject := .view "tracker_state_issues_updated"
    purpose := "Read active column issues with the most recently updated first." },
  purpose (.view "tracker_placements") "Read all direct and inherited children in tracker order.",
  purpose (.view "tracker_direct_placements") "Read immediate children in tracker order.",
  purpose (.view "tracker_inbox_active") "Read unarchived notifications with the latest first.",
  { subject := .view "tracker_inbox_unread"
    purpose := "Read unread and unarchived notifications with the latest first." },
  purpose (.view "tracker_inbox_archived") "Read archived notifications with the latest first.",
  { subject := .view "tracker_inbox_archived_unread"
    purpose := "Read unread archived notifications with the latest first." },
  purpose (.view "tracker_labels") "Read current labels in tracker order.",
  purpose (.view "tracker_all_labels") "Read the complete catalog including archived labels.",
  purpose (.view "tracker_issue_label_set") "Read the issue's label set revision.",
  { subject := .view "tracker_issue_labels"
    purpose := "Read the issue's label assignments, including retired labels." },
  purpose (.view "tracker_labelled_issues") "Read active issues using the label."]

/-! ## Flows -/

def flows : List Flow := [
  { id := "track_discussion"
    name := "Discuss a planning item"
    sentence := "A tracker member posts a comment or revises a comment they wrote."
    main := false
    starts := .actor "tracker_member"
    ends := [.field "tracker_comment" "body"] },
  { id := "maintain_issue_labels"
    name := "Maintain a label"
    sentence := "A tracker member changes the label's name, color, or description."
    main := false
    starts := .actor "tracker_member"
    ends := [.field "tracker_label" "name"]
    decisions := ["tracker_edit_label_name", "tracker_edit_label_color",
        "tracker_edit_label_description"] },
  { id := "track_inbox_state"
    name := "Manage a notification"
    sentence := "A recipient controls whether a notification is read or archived."
    main := false
    starts := .actor "tracker_member"
    ends := [.field "tracker_inbox_entry" "read_at"]
    decisions := ["tracker_edit_inbox_entry_read_at", "tracker_edit_inbox_entry_archived_at"] },
  { id := "create_workspace_child_issue"
    name := "Create a project issue"
    sentence := "A tracker member creates a teamless issue that belongs to a project or milestone."
    main := false
    starts := .actor "tracker_member"
    ends := [.field "tracker_item" "parent_id"]
    decisions := ["tracker_create_child_issue_description", "tracker_create_child_issue_priority",
        "tracker_create_child_issue_status"] },
  { id := "create_numbered_child_issue"
    name := "Create a numbered project issue"
    sentence := "A tracker member creates a numbered issue that belongs to a project or milestone."
    main := false
    starts := .actor "tracker_member"
    ends := [.field "tracker_item" "parent_id"]
    decisions := ["tracker_create_team_child_issue_description",
        "tracker_create_team_child_issue_priority"] }]

end Labels

end Curvier
