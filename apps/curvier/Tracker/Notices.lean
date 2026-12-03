import Tracker.Activity

/-!
# Assignment notices and label group moves

Notifying a new assignee and subscribing them, and moving a label group between teams and
the workspace in checked steps.
-/

open Memex Memex.KernelApp Memex.KernelAppStd Memex.DerivedTypes

namespace Curvier

/-! Expressions and checks that several commands share. -/

def assignmentDeliveryRequiresIssue : Check :=
  check "assignment_delivery_requires_issue" "Use a change on an issue." (fieldIs "i.kind" "issue")

def assignmentDeliveryDeletedIssue : Check :=
  check "assignment_delivery_deleted_issue" "Use an active issue." (neg (f "i.deleted"))

def assignmentDeliveryWorkspace : Check :=
  check "assignment_delivery_workspace" "Use a member of this workspace."
    (eq (f "m.root") (f "i.root"))

def assignmentDeliveryReachesEitherAssignee : Expr :=
  either (eq (f "e.assignee_id") (f "m.user_id")) (eq (f "e.previous_assignee_id") (f "m.user_id"))

def assignmentDeliveryRecipient : Check :=
  check "assignment_delivery_recipient" "Notify a named assignee."
    assignmentDeliveryReachesEitherAssignee

def assignmentDeliveryExcludesActor : Expr :=
  both (neg (eq (f "e.actor_id") (f "m.user_id"))) (neg (eq (f "m.user_id") (f "actor")))

def assignmentDeliveryActor : Check :=
  check "assignment_delivery_actor" "Choose an assignee other than the actor."
    assignmentDeliveryExcludesActor

def assignmentDeliverySequence : Check :=
  check "assignment_delivery_sequence" "Initialize the shared Inbox sequence."
    (isSet (f "r.mention_sequence"))

def assignmentSubscriptionWorkspace : Check :=
  check "assignment_subscription_workspace" "Use a member of this workspace."
    (eq (f "m.root") (f "i.root"))

def assignmentSubscriptionMember : Check :=
  check "assignment_subscription_member" "Subscribe the new assignee."
    (eq (f "e.assignee_id") (f "m.user_id"))

def assignmentSubscriptionMatchesIdentity : Expr :=
  either (eq (f "input.subscriber") (f "m.user_id")) (eq (f "input.subscriber") (f "actor"))

def assignmentSubscriptionIdentity : Check :=
  check "assignment_subscription_identity" "Use the assignee's subscription identity."
    assignmentSubscriptionMatchesIdentity

def assignmentSubscriptionMatchesCopiedActor : Expr :=
  either (eq (f "input.subscriber") (f "m.user_id")) (eq (f "e.actor_id") (f "m.user_id"))

def assignmentSubscriptionAlias : Check :=
  check "assignment_subscription_alias" "Only map the actor's own copied member identity."
    assignmentSubscriptionMatchesCopiedActor

def assignmentSubscriptionMatchesSubscriber : Expr := eq (f "s.subscriber") (f "input.subscriber")

def moveGroupContainer : Check :=
  check "move_group_container" "Choose an individual label to move."
    (neg (eq (f "l.is_group") (.lit (.bool true))))

def moveArchivedLabel : Check :=
  check "move_archived_label" "Choose an active label to move." (neg (isSet (f "l.archived_at")))

def moveDestinationNotGroup : Check :=
  check "move_destination_not_group" "Choose a single-select label group."
    (eq (f "destination.is_group") (.lit (.bool true)))

def moveDestinationArchived : Check :=
  check "move_destination_archived" "Choose an active label group."
    (neg (isSet (f "destination.archived_at")))

def moveDestinationOtherWorkspace : Check :=
  check "move_destination_other_workspace" "Choose a group in the label's workspace."
    (eq (f "l.root") (f "destination.root"))

def labelGroupMoveNamesTeam : Expr := either (isSet (f "l.team")) (isSet (f "destination.team"))

def labelGroupMoveSameScope : Expr :=
  either (eq (f "l.team") (f "destination.team")) (neg labelGroupMoveNamesTeam)

def moveDestinationOtherTeam : Check :=
  check "move_destination_other_team" "Choose a group in the label's scope." labelGroupMoveSameScope

def moveDestinationAlreadyCurrent : Check :=
  check "move_destination_already_current" "Choose a different group."
    (neg (eq (f "l.group") (f "destination.id")))

def labelGroupMoveInProgressDestination : Check :=
  check "label_group_move_in_progress_destination"
    "Resume the label's group move before changing its catalog entry or issue selections."
    (neg (isSet (f "destination.group_move")))

def labelGroupMoveInProgressSource : Check :=
  check "label_group_move_in_progress_source"
    "Resume the label's group move before changing its catalog entry or issue selections."
    (neg (isSet (f "source.group_move")))

def labelGroupMoveAlreadyStaging : Check :=
  check "label_group_move_already_staging" "Resume the move to finish reconciling issue selections."
    (fieldIs "a.phase" "planning")

def labelGroupMoveUnexpectedSource : Check :=
  check "label_group_move_wrong_source" "Resume the move using its recorded source."
    (neg (isSet (f "a.source")))

def labelGroupMoveMissingDestination : Check :=
  check "label_group_move_wrong_destination" "Resume the move using its recorded destination."
    (isSet (f "a.destination"))

def labelGroupMoveReservationChangedL : Check :=
  check "label_group_move_reservation_changed_l" "Resume the current label group move."
    (eq (f "l.group_move") (f "a.id"))

def labelGroupMoveReservationChangedDestination : Check :=
  check "label_group_move_reservation_changed_destination" "Resume the current label group move."
    (eq (f "destination.group_move") (f "a.id"))

def labelGroupMoveMissingSource : Check :=
  check "label_group_move_wrong_source" "Resume the move using its recorded source."
    (isSet (f "a.source"))

def labelGroupMoveReservationChangedSource : Check :=
  check "label_group_move_reservation_changed_source" "Resume the current label group move."
    (eq (f "source.group_move") (f "a.id"))

def labelGroupMoveUnexpectedDestination : Check :=
  check "label_group_move_wrong_destination" "Resume the move using its recorded destination."
    (neg (isSet (f "a.destination")))

def labelGroupMoveNotStaging : Check :=
  check "label_group_move_not_staging"
    "Verify the affected issue selections before advancing the move."
    (fieldIs "a.phase" "staging")

def labelGroupMoveIssueDifferentWorkspace : Check :=
  check "label_group_move_issue_different_workspace" "Choose an issue from the label's workspace."
    (eq (f "i.root") (f "l.root"))

def labelGroupMoveIssueWrongKind : Check :=
  check "label_group_move_issue_wrong_kind" "Choose an issue using the label."
    (fieldIs "i.kind" "issue")

def labelGroupMoveCountReached : Check :=
  check "label_group_move_count_reached" "Finish this label group move."
    (lt (f "a.processed_count") (f "a.expected_count"))

def labelGroupMoveWrongIssueOldSlot : Check :=
  check "label_group_move_wrong_issue_old_slot" "Use a selection belonging to the current issue."
    (eq (f "old_slot.item") (f "i.id"))

def labelGroupMoveWrongGroupOldSlot : Check :=
  check "label_group_move_wrong_group_old_slot" "Use a selection belonging to the recorded group."
    (eq (f "old_slot.group") (f "source.id"))

def labelGroupMoveSelectionChanged : Check :=
  check "label_group_move_selection_changed" "Recheck the label's selection in its previous group."
    (eq (f "old_slot.selected") (f "l.id"))

def labelGroupMoveWrongIssueNewSlot : Check :=
  check "label_group_move_wrong_issue_new_slot" "Use a selection belonging to the current issue."
    (eq (f "new_slot.item") (f "i.id"))

def labelGroupMoveWrongGroupNewSlot : Check :=
  check "label_group_move_wrong_group_new_slot" "Use a selection belonging to the recorded group."
    (eq (f "new_slot.group") (f "destination.id"))

def labelGroupMoveDestinationSelected : Check :=
  check "label_group_move_destination_selected" "Choose a destination with no competing selection."
    (neg (isSet (f "new_slot.selected")))

def labelGroupMoveNotStagingAtFinish : Check :=
  check "label_group_move_not_staging" "Stage the verified issue selections before finishing."
    (fieldIs "a.phase" "staging")

def labelGroupMoveUnprocessedIssues : Check :=
  check "label_group_move_unprocessed_issues"
    "Reconcile the remaining issue selections before finishing."
    (eq (f "a.processed_count") (f "a.expected_count"))

namespace Notices

/-! ## Record types -/

def trackerAssignmentDelivery : RecordType where
  id := "tracker_assignment_delivery"
  fields := [ref "event" "tracker_issue_assignment_event", fld "request" .text true]
  uniques := [["event"]]

def trackerAssignmentNotice : RecordType where
  id := "tracker_assignment_notice"
  fields := [ref "event" "tracker_issue_assignment_event", ref "member" "tracker_member",
    ref "inbox" "tracker_inbox", fld "user_id" .uuid true]
  uniques := [["event", "member"]]
  queryable := ["event", "user_id"]

def trackerLabelGroupMove : RecordType where
  id := "tracker_label_group_move"
  fields := [ref "label" "tracker_label", ref "source" "tracker_label" false,
    ref "destination" "tracker_label" false,
    choice "phase" ["planning", "staging", "complete", "refused"], fld "request" .str true,
    fld "expected_count" .int, fld "processed_count" .int, fld "refusal" .str]

def types : List RecordType := [
  trackerAssignmentDelivery, trackerAssignmentNotice, trackerLabelGroupMove]

/-! ## Commands -/

def trackerRecordAssignmentDelivery : Command where
  name := "tracker_record_assignment_delivery"
  roles := ["owner"]
  params := [refParam "event" "tracker_issue_assignment_event", param "request" .text]
  bindings := [bindInput "e" "tracker_issue_assignment_event" "event",
    bindField "i" "tracker_item" "e" "item"]
  checks := [assignmentDeliveryRequiresIssue, assignmentDeliveryDeletedIssue]
  effects := [
    .create "delivery" "tracker_assignment_delivery" [("event", f "e.id"),
      ("request", f "input.request")]]

def trackerNotifyAssignmentExisting : Command where
  name := "tracker_notify_assignment_existing"
  roles := ["owner"]
  params := [refParam "event" "tracker_issue_assignment_event", refParam "member" "tracker_member",
    param "entry" .uuid, param "details" .text, refParam "inbox" "tracker_inbox"]
  bindings := [bindInput "e" "tracker_issue_assignment_event" "event",
    bindField "i" "tracker_item" "e" "item", bindInput "m" "tracker_member" "member",
    bindField "r" "tracker_root" "i" "root", bindInput "b" "tracker_inbox" "inbox"]
  checks := [assignmentDeliveryRequiresIssue, assignmentDeliveryDeletedIssue,
    assignmentDeliveryWorkspace, assignmentDeliveryRecipient, assignmentDeliveryActor,
    assignmentDeliverySequence,
    check "assignment_delivery_inbox_member" "Use the recipient's Inbox."
      (eq (f "b.recipient") (f "m.user_id")),
    check "assignment_delivery_inbox_workspace" "Use an Inbox in this workspace."
      (eq (f "b.root") (f "i.root")),
    check "assignment_delivery_inbox_actor" "Use an Inbox other than the actor's."
      (neg (eq (f "b.operator") (f "actor")))]
  effects := [
    .create "audience" "tracker_assignment_notice" [("event", f "e.id"), ("member", f "m.id"),
      ("inbox", f "b.id"), ("user_id", f "m.user_id")],
    .update "r" [("mention_sequence", plus "r.mention_sequence" (int 1))],
    .create "notice" "tracker_inbox_entry" [("inbox", f "b.id"), ("inbox_id", f "b.id"),
      ("item", f "i.id"), ("item_id", f "i.id"), ("entry", f "input.entry"),
      ("actor_id", f "e.actor_id"), ("event_sequence", plus "r.mention_sequence" (int 1)),
      ("kinds", str "[\"assignment\"]"), ("details", f "input.details"),
      ("source", str "assignments"), ("occurred_at", f "e.updated_at"),
      ("visible", .lit (.bool true)), ("kind_assignment", .lit (.bool true))]]

def trackerNotifyAssignmentNew : Command where
  name := "tracker_notify_assignment_new"
  roles := ["owner"]
  params := [refParam "event" "tracker_issue_assignment_event", refParam "member" "tracker_member",
    param "entry" .uuid, param "details" .text]
  bindings := [bindInput "e" "tracker_issue_assignment_event" "event",
    bindField "i" "tracker_item" "e" "item", bindInput "m" "tracker_member" "member",
    bindField "r" "tracker_root" "i" "root"]
  checks := [assignmentDeliveryRequiresIssue, assignmentDeliveryDeletedIssue,
    assignmentDeliveryWorkspace, assignmentDeliveryRecipient, assignmentDeliveryActor,
    assignmentDeliverySequence]
  effects := [
    .create "b" "tracker_inbox" [("root", f "r.id"), ("recipient", f "m.user_id"),
      ("operator", f "m.user_id")],
    .create "audience" "tracker_assignment_notice" [("event", f "e.id"), ("member", f "m.id"),
      ("inbox", f "b.id"), ("user_id", f "m.user_id")],
    .update "r" [("mention_sequence", plus "r.mention_sequence" (int 1))],
    .create "notice" "tracker_inbox_entry" [("inbox", f "b.id"), ("inbox_id", f "b.id"),
      ("item", f "i.id"), ("item_id", f "i.id"), ("entry", f "input.entry"),
      ("actor_id", f "e.actor_id"), ("event_sequence", plus "r.mention_sequence" (int 1)),
      ("kinds", str "[\"assignment\"]"), ("details", f "input.details"),
      ("source", str "assignments"), ("occurred_at", f "e.updated_at"),
      ("visible", .lit (.bool true)), ("kind_assignment", .lit (.bool true))]]

def trackerSubscribeAssigneeResume : Command where
  name := "tracker_subscribe_assignee_resume"
  roles := ["owner"]
  params := [refParam "event" "tracker_issue_assignment_event", refParam "member" "tracker_member",
    param "subscriber" .uuid, refParam "subscription" "tracker_issue_subscription",
    param "subscription_revision" .int]
  bindings := [bindInput "e" "tracker_issue_assignment_event" "event",
    bindField "i" "tracker_item" "e" "item", bindInput "m" "tracker_member" "member",
    bindInput "s" "tracker_issue_subscription" "subscription"]
  checks := [assignmentDeliveryRequiresIssue, assignmentDeliveryDeletedIssue,
    assignmentSubscriptionWorkspace, assignmentSubscriptionMember, assignmentSubscriptionIdentity,
    assignmentSubscriptionAlias,
    check "assignment_subscription_issue" "Use a subscription to this issue."
      (eq (f "s.item") (f "i.id")),
    check "assignment_subscription_subscriber" "Use the assignee's subscription."
      assignmentSubscriptionMatchesSubscriber,
    check "assignment_subscription_active" "Keep the active subscription." (neg (f "s.subscribed")),
    check "assignment_subscription_revision" "Use the next subscription revision."
      mentionDeliverySubscriptionRevisionIsNext]
  effects := [
    .update "s" [("subscribed", .lit (.bool true)), ("updated_at", f "now"),
      ("assignee_revision", f "input.subscription_revision")]]

def trackerSubscribeAssigneeStart : Command where
  name := "tracker_subscribe_assignee_start"
  roles := ["owner"]
  params := [refParam "event" "tracker_issue_assignment_event", refParam "member" "tracker_member",
    param "subscriber" .uuid, param "subscriber_reason" .str]
  bindings := [bindInput "e" "tracker_issue_assignment_event" "event",
    bindField "i" "tracker_item" "e" "item", bindInput "m" "tracker_member" "member"]
  checks := [assignmentDeliveryRequiresIssue, assignmentDeliveryDeletedIssue,
    assignmentSubscriptionWorkspace, assignmentSubscriptionMember, assignmentSubscriptionIdentity,
    assignmentSubscriptionAlias]
  effects := [
    .create "subscription" "tracker_issue_subscription" [("item", f "i.id"),
      ("subscriber", f "input.subscriber"), ("subscribed", .lit (.bool true)),
      ("reason", str "manual"), ("inherited_reason", f "input.subscriber_reason"),
      ("updated_at", f "now")]]

def trackerBeginLabelGroupAttach : Command where
  name := "tracker_begin_label_group_attach"
  roles := ["owner"]
  params := [refParam "label" "tracker_label", param "request" .str,
    refParam "destination" "tracker_label"]
  bindings := [bindInput "l" "tracker_label" "label",
    bindInput "destination" "tracker_label" "destination"]
  checks := [moveGroupContainer, moveArchivedLabel,
    check "move_label_group_changed" "Refresh the label's current group."
      (neg (isSet (f "l.group"))),
    moveDestinationNotGroup, moveDestinationArchived, moveDestinationOtherWorkspace,
    moveDestinationOtherTeam, moveDestinationAlreadyCurrent, labelGroupMoveInProgressL,
    labelGroupMoveInProgressDestination]
  effects := [
    .create "a" "tracker_label_group_move" [("label", f "l.id"), ("request", f "input.request"),
      ("phase", str "planning"), ("destination", f "destination.id")],
    .update "l" [("group_move", f "a.id")], .update "destination" [("group_move", f "a.id")]]

def trackerBeginLabelGroupTransfer : Command where
  name := "tracker_begin_label_group_transfer"
  roles := ["owner"]
  params := [refParam "label" "tracker_label", param "request" .str,
    refParam "destination" "tracker_label"]
  bindings := [bindInput "l" "tracker_label" "label",
    bindField "source" "tracker_label" "l" "group",
    bindInput "destination" "tracker_label" "destination"]
  checks := [moveGroupContainer, moveArchivedLabel, moveDestinationNotGroup,
    moveDestinationArchived, moveDestinationOtherWorkspace, moveDestinationOtherTeam,
    moveDestinationAlreadyCurrent, labelGroupMoveInProgressL, labelGroupMoveInProgressSource,
    labelGroupMoveInProgressDestination]
  effects := [
    .create "a" "tracker_label_group_move" [("label", f "l.id"), ("request", f "input.request"),
      ("phase", str "planning"), ("source", f "source.id"), ("destination", f "destination.id")],
    .update "l" [("group_move", f "a.id")], .update "source" [("group_move", f "a.id")],
    .update "destination" [("group_move", f "a.id")]]

def trackerBeginLabelGroupDetach : Command where
  name := "tracker_begin_label_group_detach"
  roles := ["owner"]
  params := [refParam "label" "tracker_label", param "request" .str]
  bindings := [bindInput "l" "tracker_label" "label",
    bindField "source" "tracker_label" "l" "group"]
  checks := [moveGroupContainer, moveArchivedLabel, labelGroupMoveInProgressL,
    labelGroupMoveInProgressSource]
  effects := [
    .create "a" "tracker_label_group_move" [("label", f "l.id"), ("request", f "input.request"),
      ("phase", str "planning"), ("source", f "source.id")],
    .update "l" [("group_move", f "a.id")], .update "source" [("group_move", f "a.id")]]

def trackerRefuseLabelGroupAttach : Command where
  name := "tracker_refuse_label_group_attach"
  roles := ["owner"]
  params := [refParam "move" "tracker_label_group_move", param "reason" .str]
  bindings := [bindInput "a" "tracker_label_group_move" "move",
    bindField "l" "tracker_label" "a" "label",
    bindField "destination" "tracker_label" "a" "destination"]
  checks := [labelGroupMoveAlreadyStaging, labelGroupMoveUnexpectedSource,
    labelGroupMoveMissingDestination, labelGroupMoveReservationChangedL,
    labelGroupMoveReservationChangedDestination]
  effects := [.update "a" [("phase", str "refused"), ("refusal", f "input.reason")],
    .update "l" [("group_move", .lit .none)], .update "destination" [("group_move", .lit .none)]]

def trackerRefuseLabelGroupTransfer : Command where
  name := "tracker_refuse_label_group_transfer"
  roles := ["owner"]
  params := [refParam "move" "tracker_label_group_move", param "reason" .str]
  bindings := [bindInput "a" "tracker_label_group_move" "move",
    bindField "l" "tracker_label" "a" "label", bindField "source" "tracker_label" "a" "source",
    bindField "destination" "tracker_label" "a" "destination"]
  checks := [labelGroupMoveAlreadyStaging, labelGroupMoveMissingSource,
    labelGroupMoveMissingDestination, labelGroupMoveReservationChangedL,
    labelGroupMoveReservationChangedSource, labelGroupMoveReservationChangedDestination]
  effects := [.update "a" [("phase", str "refused"), ("refusal", f "input.reason")],
    .update "l" [("group_move", .lit .none)], .update "source" [("group_move", .lit .none)],
    .update "destination" [("group_move", .lit .none)]]

def trackerRefuseLabelGroupDetach : Command where
  name := "tracker_refuse_label_group_detach"
  roles := ["owner"]
  params := [refParam "move" "tracker_label_group_move", param "reason" .str]
  bindings := [bindInput "a" "tracker_label_group_move" "move",
    bindField "l" "tracker_label" "a" "label", bindField "source" "tracker_label" "a" "source"]
  checks := [labelGroupMoveAlreadyStaging, labelGroupMoveMissingSource,
    labelGroupMoveUnexpectedDestination, labelGroupMoveReservationChangedL,
    labelGroupMoveReservationChangedSource]
  effects := [.update "a" [("phase", str "refused"), ("refusal", f "input.reason")],
    .update "l" [("group_move", .lit .none)], .update "source" [("group_move", .lit .none)]]

def trackerStageLabelGroupMove : Command where
  name := "tracker_stage_label_group_move"
  roles := ["owner"]
  params := [refParam "move" "tracker_label_group_move", param "count" .int]
  bindings := [bindInput "a" "tracker_label_group_move" "move",
    bindField "l" "tracker_label" "a" "label"]
  checks := [labelGroupMoveReservationChangedL,
    check "label_group_move_already_staging" "Resume the move using its recorded issue count."
      (fieldIs "a.phase" "planning"),
    check "label_group_move_negative_count" "Supply the number of issues using the label."
      (atLeast (f "input.count") 0)]
  effects := [
    .update "a" [("phase", str "staging"), ("expected_count", f "input.count"),
      ("processed_count", int 0)]]

def trackerAdvanceLabelGroupAttach : Command where
  name := "tracker_advance_label_group_attach"
  roles := ["owner"]
  params := [refParam "move" "tracker_label_group_move", refParam "issue" "tracker_item"]
  bindings := [bindInput "a" "tracker_label_group_move" "move",
    bindField "l" "tracker_label" "a" "label",
    bindField "destination" "tracker_label" "a" "destination", bindInput "i" "tracker_item" "issue"]
  checks := [labelGroupMoveUnexpectedSource, labelGroupMoveMissingDestination,
    labelGroupMoveReservationChangedL, labelGroupMoveReservationChangedDestination,
    labelGroupMoveNotStaging, labelGroupMoveIssueDifferentWorkspace, labelGroupMoveIssueWrongKind,
    labelGroupMoveCountReached]
  effects := [
    .create "new_slot" "tracker_issue_label_group_slot" [("item", f "i.id"),
      ("group", f "destination.id"), ("item_id", f "i.id"), ("group_id", f "destination.id"),
      ("selected", f "l.id")],
    .update "a" [("processed_count", plus "a.processed_count" (int 1))]]

def trackerAdvanceLabelGroupTransfer : Command where
  name := "tracker_advance_label_group_transfer"
  roles := ["owner"]
  params := [refParam "move" "tracker_label_group_move", refParam "issue" "tracker_item",
    refParam "source_slot" "tracker_issue_label_group_slot"]
  bindings := [bindInput "a" "tracker_label_group_move" "move",
    bindField "l" "tracker_label" "a" "label", bindField "source" "tracker_label" "a" "source",
    bindField "destination" "tracker_label" "a" "destination", bindInput "i" "tracker_item" "issue",
    bindInput "old_slot" "tracker_issue_label_group_slot" "source_slot"]
  checks := [labelGroupMoveMissingSource, labelGroupMoveMissingDestination,
    labelGroupMoveReservationChangedL, labelGroupMoveReservationChangedSource,
    labelGroupMoveReservationChangedDestination, labelGroupMoveNotStaging,
    labelGroupMoveIssueDifferentWorkspace, labelGroupMoveIssueWrongKind, labelGroupMoveCountReached,
    labelGroupMoveWrongIssueOldSlot, labelGroupMoveWrongGroupOldSlot,
    labelGroupMoveSelectionChanged]
  effects := [.update "old_slot" [("selected", .lit .none)],
    .create "new_slot" "tracker_issue_label_group_slot" [("item", f "i.id"),
      ("group", f "destination.id"), ("item_id", f "i.id"), ("group_id", f "destination.id"),
      ("selected", f "l.id")],
    .update "a" [("processed_count", plus "a.processed_count" (int 1))]]

def trackerAdvanceLabelGroupDetach : Command where
  name := "tracker_advance_label_group_detach"
  roles := ["owner"]
  params := [refParam "move" "tracker_label_group_move", refParam "issue" "tracker_item",
    refParam "source_slot" "tracker_issue_label_group_slot"]
  bindings := [bindInput "a" "tracker_label_group_move" "move",
    bindField "l" "tracker_label" "a" "label", bindField "source" "tracker_label" "a" "source",
    bindInput "i" "tracker_item" "issue",
    bindInput "old_slot" "tracker_issue_label_group_slot" "source_slot"]
  checks := [labelGroupMoveMissingSource, labelGroupMoveUnexpectedDestination,
    labelGroupMoveReservationChangedL, labelGroupMoveReservationChangedSource,
    labelGroupMoveNotStaging, labelGroupMoveIssueDifferentWorkspace, labelGroupMoveIssueWrongKind,
    labelGroupMoveCountReached, labelGroupMoveWrongIssueOldSlot, labelGroupMoveWrongGroupOldSlot,
    labelGroupMoveSelectionChanged]
  effects := [.update "old_slot" [("selected", .lit .none)],
    .update "a" [("processed_count", plus "a.processed_count" (int 1))]]

def trackerAdvanceLabelGroupAttachExisting : Command where
  name := "tracker_advance_label_group_attach_existing"
  roles := ["owner"]
  params := [refParam "move" "tracker_label_group_move", refParam "issue" "tracker_item",
    refParam "destination_slot" "tracker_issue_label_group_slot"]
  bindings := [bindInput "a" "tracker_label_group_move" "move",
    bindField "l" "tracker_label" "a" "label",
    bindField "destination" "tracker_label" "a" "destination", bindInput "i" "tracker_item" "issue",
    bindInput "new_slot" "tracker_issue_label_group_slot" "destination_slot"]
  checks := [labelGroupMoveUnexpectedSource, labelGroupMoveMissingDestination,
    labelGroupMoveReservationChangedL, labelGroupMoveReservationChangedDestination,
    labelGroupMoveNotStaging, labelGroupMoveIssueDifferentWorkspace, labelGroupMoveIssueWrongKind,
    labelGroupMoveCountReached, labelGroupMoveWrongIssueNewSlot, labelGroupMoveWrongGroupNewSlot,
    labelGroupMoveDestinationSelected]
  effects := [.update "new_slot" [("selected", f "l.id")],
    .update "a" [("processed_count", plus "a.processed_count" (int 1))]]

def trackerAdvanceLabelGroupTransferExisting : Command where
  name := "tracker_advance_label_group_transfer_existing"
  roles := ["owner"]
  params := [refParam "move" "tracker_label_group_move", refParam "issue" "tracker_item",
    refParam "source_slot" "tracker_issue_label_group_slot",
    refParam "destination_slot" "tracker_issue_label_group_slot"]
  bindings := [bindInput "a" "tracker_label_group_move" "move",
    bindField "l" "tracker_label" "a" "label", bindField "source" "tracker_label" "a" "source",
    bindField "destination" "tracker_label" "a" "destination", bindInput "i" "tracker_item" "issue",
    bindInput "old_slot" "tracker_issue_label_group_slot" "source_slot",
    bindInput "new_slot" "tracker_issue_label_group_slot" "destination_slot"]
  checks := [labelGroupMoveMissingSource, labelGroupMoveMissingDestination,
    labelGroupMoveReservationChangedL, labelGroupMoveReservationChangedSource,
    labelGroupMoveReservationChangedDestination, labelGroupMoveNotStaging,
    labelGroupMoveIssueDifferentWorkspace, labelGroupMoveIssueWrongKind, labelGroupMoveCountReached,
    labelGroupMoveWrongIssueOldSlot, labelGroupMoveWrongGroupOldSlot,
    labelGroupMoveSelectionChanged, labelGroupMoveWrongIssueNewSlot,
    labelGroupMoveWrongGroupNewSlot, labelGroupMoveDestinationSelected]
  effects := [.update "old_slot" [("selected", .lit .none)],
    .update "new_slot" [("selected", f "l.id")],
    .update "a" [("processed_count", plus "a.processed_count" (int 1))]]

def trackerFinishLabelGroupAttach : Command where
  name := "tracker_finish_label_group_attach"
  roles := ["owner"]
  params := [refParam "move" "tracker_label_group_move"]
  bindings := [bindInput "a" "tracker_label_group_move" "move",
    bindField "l" "tracker_label" "a" "label",
    bindField "destination" "tracker_label" "a" "destination"]
  checks := [labelGroupMoveUnexpectedSource, labelGroupMoveMissingDestination,
    labelGroupMoveReservationChangedL, labelGroupMoveReservationChangedDestination,
    labelGroupMoveNotStagingAtFinish, labelGroupMoveUnprocessedIssues]
  effects := [.update "a" [("phase", str "complete")],
    .update "l" [("group_move", .lit .none), ("updated_at", f "now"), ("group", f "destination.id")],
    .update "destination" [("group_move", .lit .none)]]

def trackerFinishLabelGroupTransfer : Command where
  name := "tracker_finish_label_group_transfer"
  roles := ["owner"]
  params := [refParam "move" "tracker_label_group_move"]
  bindings := [bindInput "a" "tracker_label_group_move" "move",
    bindField "l" "tracker_label" "a" "label", bindField "source" "tracker_label" "a" "source",
    bindField "destination" "tracker_label" "a" "destination"]
  checks := [labelGroupMoveMissingSource, labelGroupMoveMissingDestination,
    labelGroupMoveReservationChangedL, labelGroupMoveReservationChangedSource,
    labelGroupMoveReservationChangedDestination, labelGroupMoveNotStagingAtFinish,
    labelGroupMoveUnprocessedIssues]
  effects := [.update "a" [("phase", str "complete")],
    .update "l" [("group_move", .lit .none), ("updated_at", f "now"), ("group", f "destination.id")],
    .update "source" [("group_move", .lit .none)],
    .update "destination" [("group_move", .lit .none)]]

def trackerFinishLabelGroupDetach : Command where
  name := "tracker_finish_label_group_detach"
  roles := ["owner"]
  params := [refParam "move" "tracker_label_group_move"]
  bindings := [bindInput "a" "tracker_label_group_move" "move",
    bindField "l" "tracker_label" "a" "label", bindField "source" "tracker_label" "a" "source"]
  checks := [labelGroupMoveMissingSource, labelGroupMoveUnexpectedDestination,
    labelGroupMoveReservationChangedL, labelGroupMoveReservationChangedSource,
    labelGroupMoveNotStagingAtFinish, labelGroupMoveUnprocessedIssues]
  effects := [.update "a" [("phase", str "complete")],
    .update "l" [("group_move", .lit .none), ("updated_at", f "now"), ("group", .lit .none)],
    .update "source" [("group_move", .lit .none)]]

def commands : List Command := [
  trackerRecordAssignmentDelivery, trackerNotifyAssignmentExisting, trackerNotifyAssignmentNew,
  trackerSubscribeAssigneeResume, trackerSubscribeAssigneeStart, trackerBeginLabelGroupAttach,
  trackerBeginLabelGroupTransfer, trackerBeginLabelGroupDetach, trackerRefuseLabelGroupAttach,
  trackerRefuseLabelGroupTransfer, trackerRefuseLabelGroupDetach, trackerStageLabelGroupMove,
  trackerAdvanceLabelGroupAttach, trackerAdvanceLabelGroupTransfer, trackerAdvanceLabelGroupDetach,
  trackerAdvanceLabelGroupAttachExisting, trackerAdvanceLabelGroupTransferExisting,
  trackerFinishLabelGroupAttach, trackerFinishLabelGroupTransfer, trackerFinishLabelGroupDetach]

/-! ## Views -/

def trackerAllLabelledIssuesView : View where
  name := "tracker_all_labelled_issues"
  root := "tracker_label"
  member := "tracker_item"
  relation := "labels"
  reason := str "issue"

def views : List View := [trackerAllLabelledIssuesView]

/-! ## Conditions -/

def conditions : List Condition := [
  { id := "assignment_new_member_matches"
    meaning := "The subscription belongs to the new assignee."
    holds := .expr (eq (f "e.assignee_id") (f "m.user_id"))
    examples := [
        { env := [("e.assignee_id", .str "member"), ("m.user_id", .str "member")], holds := true },
        { env := [("e.assignee_id", .str "other"), ("m.user_id", .str "member")], holds := false }]
    question := "Is this the new assignee?" },
  { id := "assignment_delivery_reaches_either_assignee"
    meaning := "The new and former assignees receive the notification."
    holds := .expr assignmentDeliveryReachesEitherAssignee
    examples := [
        { env := [("e.previous_assignee_id", .str "member"), ("m.user_id", .str "member")]
          holds := true },
        { env := [("e.assignee_id", .str "other"), ("m.user_id", .str "member")], holds := false }]
    question := "Was this member named?" },
  { id := "assignment_delivery_excludes_actor"
    meaning := "The actor receives no notification for their own change."
    holds := .expr assignmentDeliveryExcludesActor
    examples := [
        { env := [("e.actor_id", .str "other"), ("actor", .str "other"),
              ("m.user_id", .str "member")]
          holds := true },
        { env := [("e.actor_id", .str "member"), ("actor", .str "other"),
              ("m.user_id", .str "member")]
          holds := false }]
    question := "Is this another member?" },
  { id := "assignment_subscription_matches_identity"
    meaning := "The subscription uses the member's identity or the copied actor's mapped identity."
    holds := .expr assignmentSubscriptionMatchesIdentity
    examples := [
        { env := [("input.subscriber", .str "member"), ("m.user_id", .str "member")]
          holds := true },
        { env := [("input.subscriber", .str "other"), ("m.user_id", .str "member")]
          holds := false }]
    question := "Does the subscription identity match the assignee?" },
  { id := "assignment_subscription_matches_copied_actor"
    meaning := "Only the copied actor's member identity may share the actor's subscriber identity."
    holds := .expr assignmentSubscriptionMatchesCopiedActor
    examples := [
        { env := [("input.subscriber", .str "operator"), ("m.user_id", .str "member"),
              ("e.actor_id", .str "member")]
          holds := true },
        { env := [("input.subscriber", .str "operator"), ("m.user_id", .str "member"),
              ("e.actor_id", .str "other")]
          holds := false }]
    question := "Does a mapped subscriber use the actor's own member identity?" },
  { id := "assignment_subscription_matches_subscriber"
    meaning := "The retained subscription belongs to the intended subscriber."
    holds := .expr assignmentSubscriptionMatchesSubscriber
    examples := [
        { env := [("s.subscriber", .str "member"), ("input.subscriber", .str "member")]
          holds := true },
        { env := [("s.subscriber", .str "other"), ("input.subscriber", .str "member")]
          holds := false }]
    question := "Is this the assignee's subscription?" },
  { id := "label_group_move_names_team"
    meaning := "The label or the destination group belongs to a team."
    holds := .expr labelGroupMoveNamesTeam
    examples := [{ env := [("l.team", .str "team")], holds := true }, { env := [], holds := false }]
    question := "Does either side name a team?" },
  { id := "label_group_move_same_scope"
    meaning := "The label and destination group belong to the same team or both belong to the workspace."
    holds := .expr labelGroupMoveSameScope
    examples := [
        { env := [("l.team", .str "team"), ("destination.team", .str "team")], holds := true },
        { env := [("l.team", .str "team"), ("destination.team", .str "other")], holds := false }]
    question := "Can this label join the destination group?" }]

/-! ## Labels and purposes -/

def notes : List Note := [
  { subject := .field "tracker_issue_subscription" "assignee_revision"
    label := "Revision restored by assignment"
    unit := some "revisions" },
  label (.field "tracker_assignment_delivery" "event") "Assignment event",
  label (.field "tracker_assignment_delivery" "request") "Exact delivery plan",
  label (.field "tracker_assignment_notice" "event") "Assignment event",
  label (.field "tracker_assignment_notice" "member") "Named assignee",
  label (.field "tracker_assignment_notice" "inbox") "Recipient Inbox",
  label (.field "tracker_assignment_notice" "user_id") "Recipient identifier",
  { subject := .command "tracker_record_assignment_delivery"
    purpose := "Commit planned Inbox and subscription effects with the assignment." },
  label (.input "tracker_record_assignment_delivery" "event") "Saved assignment event",
  label (.input "tracker_record_assignment_delivery" "request") "Exact assignment delivery plan",
  { subject := .command "tracker_notify_assignment_existing"
    purpose := "Commit planned Inbox and subscription effects with the assignment." },
  label (.input "tracker_notify_assignment_existing" "event") "Saved assignment event",
  label (.input "tracker_notify_assignment_existing" "member") "Named assignee",
  label (.input "tracker_notify_assignment_existing" "entry") "Inbox entry identifier",
  label (.input "tracker_notify_assignment_existing" "details") "New and former assignees",
  label (.input "tracker_notify_assignment_existing" "inbox") "Recipient Inbox",
  { subject := .command "tracker_notify_assignment_new"
    purpose := "Commit planned Inbox and subscription effects with the assignment." },
  label (.input "tracker_notify_assignment_new" "event") "Saved assignment event",
  label (.input "tracker_notify_assignment_new" "member") "Named assignee",
  label (.input "tracker_notify_assignment_new" "entry") "Inbox entry identifier",
  label (.input "tracker_notify_assignment_new" "details") "New and former assignees",
  { subject := .command "tracker_subscribe_assignee_resume"
    purpose := "Commit planned Inbox and subscription effects with the assignment." },
  label (.input "tracker_subscribe_assignee_resume" "event") "Saved assignment event",
  label (.input "tracker_subscribe_assignee_resume" "member") "Named assignee",
  label (.input "tracker_subscribe_assignee_resume" "subscriber") "Assignee subscription identity",
  label (.input "tracker_subscribe_assignee_resume" "subscription") "Inactive subscription",
  { subject := .input "tracker_subscribe_assignee_resume" "subscription_revision"
    label := "Next subscription revision"
    unit := some "revisions" },
  { subject := .command "tracker_subscribe_assignee_start"
    purpose := "Commit planned Inbox and subscription effects with the assignment." },
  label (.input "tracker_subscribe_assignee_start" "event") "Saved assignment event",
  label (.input "tracker_subscribe_assignee_start" "member") "Named assignee",
  label (.input "tracker_subscribe_assignee_start" "subscriber") "Assignee subscription identity",
  { subject := .input "tracker_subscribe_assignee_start" "subscriber_reason"
    label := "Assignee or copied active reason" },
  label (.field "tracker_label" "group_move") "Current label group move",
  label (.field "tracker_label_group_move" "label") "Moving label",
  label (.field "tracker_label_group_move" "source") "Former label group",
  label (.field "tracker_label_group_move" "destination") "Destination label group",
  label (.field "tracker_label_group_move" "phase") "Group move progress",
  label (.field "tracker_label_group_move" "request") "Exact request identity",
  label (.field "tracker_label_group_move" "expected_count") "Issues using the label" "issues",
  label (.field "tracker_label_group_move" "processed_count") "Reconciled issue selections" "issues",
  label (.field "tracker_label_group_move" "refusal") "Recorded refusal reason",
  { subject := .view "tracker_all_labelled_issues"
    purpose := "Read every issue using a label, including issues in Trash." },
  { subject := .command "tracker_begin_label_group_attach"
    purpose := "Reserve the label and affected groups while verifying issue selections." },
  label (.input "tracker_begin_label_group_attach" "label") "Label to move",
  label (.input "tracker_begin_label_group_attach" "request") "Exact request identity",
  label (.input "tracker_begin_label_group_attach" "destination") "Destination label group",
  { subject := .command "tracker_begin_label_group_transfer"
    purpose := "Reserve the label and affected groups while verifying issue selections." },
  label (.input "tracker_begin_label_group_transfer" "label") "Label to move",
  label (.input "tracker_begin_label_group_transfer" "request") "Exact request identity",
  label (.input "tracker_begin_label_group_transfer" "destination") "Destination label group",
  { subject := .command "tracker_begin_label_group_detach"
    purpose := "Reserve the label and affected groups while verifying issue selections." },
  label (.input "tracker_begin_label_group_detach" "label") "Label to move",
  label (.input "tracker_begin_label_group_detach" "request") "Exact request identity",
  { subject := .command "tracker_refuse_label_group_attach"
    purpose := "Release the reservations for a move refused before changing issue selections." },
  label (.input "tracker_refuse_label_group_attach" "move") "Current label group move",
  label (.input "tracker_refuse_label_group_attach" "reason") "Reason for refusing the group move",
  { subject := .command "tracker_refuse_label_group_transfer"
    purpose := "Release the reservations for a move refused before changing issue selections." },
  label (.input "tracker_refuse_label_group_transfer" "move") "Current label group move",
  label (.input "tracker_refuse_label_group_transfer" "reason") "Reason for refusing the group move",
  { subject := .command "tracker_refuse_label_group_detach"
    purpose := "Release the reservations for a move refused before changing issue selections." },
  label (.input "tracker_refuse_label_group_detach" "move") "Current label group move",
  label (.input "tracker_refuse_label_group_detach" "reason") "Reason for refusing the group move",
  { subject := .command "tracker_stage_label_group_move"
    purpose := "Record the total after verifying that the move preserves every issue's selection." },
  label (.input "tracker_stage_label_group_move" "move") "Current label group move",
  { subject := .input "tracker_stage_label_group_move" "count"
    label := "Number of issues using the label"
    unit := some "issues" },
  { subject := .command "tracker_advance_label_group_attach"
    purpose := "Reconcile one issue's group selections and record its progress." },
  label (.input "tracker_advance_label_group_attach" "move") "Current label group move",
  label (.input "tracker_advance_label_group_attach" "issue") "Issue using the moved label",
  { subject := .command "tracker_advance_label_group_transfer"
    purpose := "Reconcile one issue's group selections and record its progress." },
  label (.input "tracker_advance_label_group_transfer" "move") "Current label group move",
  label (.input "tracker_advance_label_group_transfer" "issue") "Issue using the moved label",
  { subject := .input "tracker_advance_label_group_transfer" "source_slot"
    label := "Issue's selection in the former group" },
  { subject := .command "tracker_advance_label_group_detach"
    purpose := "Reconcile one issue's group selections and record its progress." },
  label (.input "tracker_advance_label_group_detach" "move") "Current label group move",
  label (.input "tracker_advance_label_group_detach" "issue") "Issue using the moved label",
  { subject := .input "tracker_advance_label_group_detach" "source_slot"
    label := "Issue's selection in the former group" },
  { subject := .command "tracker_advance_label_group_attach_existing"
    purpose := "Reconcile one issue's group selections and record its progress." },
  label (.input "tracker_advance_label_group_attach_existing" "move") "Current label group move",
  label (.input "tracker_advance_label_group_attach_existing" "issue") "Issue using the moved label",
  { subject := .input "tracker_advance_label_group_attach_existing" "destination_slot"
    label := "Issue's empty selection in the destination group" },
  { subject := .command "tracker_advance_label_group_transfer_existing"
    purpose := "Reconcile one issue's group selections and record its progress." },
  label (.input "tracker_advance_label_group_transfer_existing" "move") "Current label group move",
  { subject := .input "tracker_advance_label_group_transfer_existing" "issue"
    label := "Issue using the moved label" },
  { subject := .input "tracker_advance_label_group_transfer_existing" "source_slot"
    label := "Issue's selection in the former group" },
  { subject := .input "tracker_advance_label_group_transfer_existing" "destination_slot"
    label := "Issue's empty selection in the destination group" },
  { subject := .command "tracker_finish_label_group_attach"
    purpose := "Make the new group visible and release the reservations after every issue is reconciled." },
  label (.input "tracker_finish_label_group_attach" "move") "Current label group move",
  { subject := .command "tracker_finish_label_group_transfer"
    purpose := "Make the new group visible and release the reservations after every issue is reconciled." },
  label (.input "tracker_finish_label_group_transfer" "move") "Current label group move",
  { subject := .command "tracker_finish_label_group_detach"
    purpose := "Make the new group visible and release the reservations after every issue is reconciled." },
  label (.input "tracker_finish_label_group_detach" "move") "Current label group move"]

end Notices

end Curvier
