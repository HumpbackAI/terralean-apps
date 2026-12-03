import Tracker.Rollover

/-!
# Planning lists, project conversion and mentions

Saved planning list views, converting an issue into a project, and mentions in comments
delivered to inboxes.
-/

open Memex Memex.KernelApp Memex.KernelAppStd Memex.DerivedTypes

namespace Curvier

/-! Expressions and checks that several commands share. -/

def planningViewAllowsResult : Expr :=
  either (fieldIs "input.result_kind" "project") (fieldIs "input.result_kind" "initiative")

def planningViewResultKind : Check :=
  check "planning_view_result_kind" "Choose a project or initiative list." planningViewAllowsResult

def onlyProjectListsUseTeamScope : Expr :=
  either (fieldIs "input.result_kind" "project") (neg (f "input.team_context"))

def planningViewTeamScope : Check :=
  check "planning_view_team_scope" "Use workspace scope for an initiative list."
    onlyProjectListsUseTeamScope

def onlyProjectListsUseInitiativeScope : Expr :=
  either (fieldIs "input.result_kind" "project") (neg (isSet (f "input.context")))

def planningViewInitiativeScope : Check :=
  check "planning_view_initiative_scope" "Use workspace scope for an initiative list."
    onlyProjectListsUseInitiativeScope

def planningViewTeamMatchesScope : Expr := eq (f "input.team_context") (isSet (f "input.team"))

def planningViewTeamContext : Check :=
  check "planning_view_team_context" "Select a team only for team scope."
    planningViewTeamMatchesScope

def planningViewHasOneScope : Expr :=
  neg (both (f "input.team_context") (isSet (f "input.context")))

def planningViewOneScope : Check :=
  check "planning_view_one_scope" "Choose only one view destination." planningViewHasOneScope

def planningViewContextIsInitiative : Expr :=
  either (neg (isSet (f "input.context"))) (fieldIs "c.kind" "initiative")

def planningViewContextKind : Check :=
  check "planning_view_context_kind" "Choose an initiative." planningViewContextIsInitiative

def planningViewContextInWorkspace : Expr :=
  either (neg (isSet (f "input.context"))) (eq (f "c.root") (f "r.id"))

def planningViewContextWorkspace : Check :=
  check "planning_view_context_workspace" "Choose an initiative in this workspace."
    planningViewContextInWorkspace

def planningViewContextDeleted : Check :=
  check "planning_view_context_deleted" "Choose an active initiative." (neg (f "c.deleted"))

def planningViewKeepsListKind : Expr := eq (f "v.result_kind") (f "input.result_kind")

def inactiveConversionIssue : Check :=
  check "inactive_conversion_issue" "Choose an active issue to convert." trackerEditActiveIssue

def conversionProjectIsActive : Expr := both (neg (f "p.deleted")) (fieldIs "p.kind" "project")

def inactiveConversionProject : Check :=
  check "inactive_conversion_project" "Choose an active destination project."
    conversionProjectIsActive

def missingConversionSource : Check :=
  check "missing_conversion_source" "Choose a project created from an issue."
    (isSet (f "p.conversion_source"))

def foreignConversionProject : Check :=
  check "foreign_conversion_project" "Choose a project in this issue's workspace."
    (eq (f "i.root") (f "p.root"))

def conversionPreservesDescendantTitle : Expr :=
  either (eq (f "i.id") (f "p.conversion_source")) (eq (f "i.title") (f "input.title"))

def conversionDescendantTitle : Check :=
  check "conversion_descendant_title" "Keep the original title on each descendant."
    conversionPreservesDescendantTitle

def missingConversionTitle : Check :=
  check "missing_conversion_title" "Keep a nonempty title on the original issue."
    (fieldIsNot "input.title" "")

def inactiveConvertedIssue : Check :=
  check "inactive_conversion_issue" "Choose an active converted issue." trackerEditActiveIssue

def conversionPlacementNotMoved : Check :=
  check "conversion_placement_not_moved" "Move the issue to the converted project first."
    (eq (f "i.parent_id") (f "p.id"))

def conversionPlacementIsCurrent : Check :=
  check "conversion_placement_is_current" "Keep the placement in the converted project."
    (neg (eq (f "e.anchor") (f "p.id")))

def mentionItemDeleted : Check :=
  check "mention_item_deleted" "Choose a comment on an active item." (neg (f "i.deleted"))

def mentionCommentDeleted : Check :=
  check "mention_comment_deleted" "Choose a comment that is still active." (neg (f "c.deleted"))

def mentionAuthorOnly : Check :=
  check "mention_author_only" "Resolve mentions for your own comment."
    (eq (f "c.author_id") (f "actor"))

def mentionMemberWorkspace : Check :=
  check "mention_member_workspace" "Mention a member from this workspace."
    (eq (f "m.root") (f "i.root"))

def mentionRevisionInvalid : Check :=
  check "mention_revision_invalid" "Use the saved comment revision."
    (lt (int 0) (f "input.comment_revision"))

def mentionDeliveryRequiresIssue : Check :=
  check "mention_delivery_requires_issue" "Deliver notifications for issue comments."
    (fieldIs "i.kind" "issue")

def mentionDeliveryToSelf : Check :=
  check "mention_delivery_to_self" "Choose a member other than the author."
    (neg (eq (f "m.user_id") (f "actor")))

def mentionSequenceMissing : Check :=
  check "mention_sequence_missing" "Initialize the workspace notification position first."
    (isSet (f "r.mention_sequence"))

def mentionDeliveryWrongRecipient : Check :=
  check "mention_delivery_wrong_recipient" "Use the mentioned member's Inbox."
    (eq (f "b.recipient") (f "m.user_id"))

def mentionDeliveryWrongWorkspace : Check :=
  check "mention_delivery_wrong_workspace" "Use an Inbox in the issue's workspace."
    (eq (f "b.root") (f "i.root"))

def mentionDeliveryOperatorIsAuthor : Check :=
  check "mention_delivery_operator_is_author" "Choose an Inbox other than the author's."
    (neg (eq (f "b.operator") (f "actor")))

def mentionSubscriptionWrongIssue : Check :=
  check "mention_subscription_wrong_issue" "Use a subscription to the mentioned issue."
    (eq (f "s.item") (f "i.id"))

def mentionSubscriptionWrongOperator : Check :=
  check "mention_subscription_wrong_member" "Use the mentioned member's subscription."
    (eq (f "s.subscriber") (f "b.operator"))

def mentionDeliverySubscriptionRevisionIsNext : Expr := lt (int 1) (f "input.subscription_revision")

def mentionSubscriptionRevisionInvalid : Check :=
  check "mention_subscription_revision_invalid" "Use the next subscription revision."
    mentionDeliverySubscriptionRevisionIsNext

def mentionSubscriptionWrongMember : Check :=
  check "mention_subscription_wrong_member" "Use the mentioned member's subscription."
    (eq (f "s.subscriber") (f "m.user_id"))

namespace Conversion

/-! ## Record types -/

def trackerCommentMention : RecordType where
  id := "tracker_comment_mention"
  fields := [ref "comment" "tracker_comment", ref "item" "tracker_item",
    ref "member" "tracker_member", fld "user_id" .uuid true, fld "comment_revision" .int true]
  uniques := [["comment", "comment_revision", "member"]]
  queryable := ["comment", "comment_revision", "user_id", "item"]

def trackerCommentMentionWrite : RecordType where
  id := "tracker_comment_mention_write"
  fields := [ref "comment" "tracker_comment", fld "request" .text true]

def trackerMentionDelivery : RecordType where
  id := "tracker_mention_delivery"
  fields := [ref "comment" "tracker_comment", ref "member" "tracker_member",
    ref "inbox" "tracker_inbox", fld "user_id" .uuid true]
  uniques := [["comment", "member"]]
  queryable := ["comment", "user_id"]

def types : List RecordType := [
  trackerCommentMention, trackerCommentMentionWrite, trackerMentionDelivery]

/-! ## Commands -/

def trackerCreatePlanningListView : Command where
  name := "tracker_create_planning_list_view"
  roles := ["owner", "admin", "member"]
  params := [refParam "root" "tracker_root", param "request_hash" .str, param "name" .str,
    param "description" .text, param "display_order" .int, refParam "team" "tracker_team" false,
    param "team_context" .bool, param "expression" .text, param "result_kind" .str,
    refParam "context" "tracker_item" false]
  bindings := [bindInput "r" "tracker_root" "root",
    bindInput "t" "tracker_team" "team" (optional := true),
    bindInput "c" "tracker_item" "context" (optional := true)]
  checks := [sharedViewEmptyName, sharedViewContextMissing, sharedViewTeamWorkspace,
    sharedViewTeamDeleted, sharedViewOrderRange, sharedViewOrderLowerBound,
    sharedViewEmptyExpression, planningViewResultKind, planningViewTeamScope,
    planningViewInitiativeScope, planningViewTeamContext, planningViewOneScope,
    planningViewContextKind, planningViewContextWorkspace, planningViewContextDeleted]
  effects := [
    .create "v" "tracker_shared_view" [("root", f "r.id"), ("owner_id", f "actor"),
      ("revision", int 1), ("deleted", .lit (.bool false)), ("created_at", f "now"),
      ("updated_at", f "now"), ("name", f "input.name"), ("description", f "input.description"),
      ("display_order", f "input.display_order"), ("team", f "input.team"),
      ("team_context", f "input.team_context"), ("expression", f "input.expression"),
      ("result_kind", f "input.result_kind"), ("context_kind", f "c.kind"), ("context", f "c.id")]]

def trackerUpdatePlanningListView : Command where
  name := "tracker_update_planning_list_view"
  roles := ["owner", "admin", "member"]
  params := [refParam "root" "tracker_root", refParam "view" "tracker_shared_view",
    param "expected_revision" .int, param "request_hash" .str, param "name" .str,
    param "description" .text, param "display_order" .int, refParam "team" "tracker_team" false,
    param "team_context" .bool, param "expression" .text, param "result_kind" .str,
    refParam "context" "tracker_item" false]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "v" "tracker_shared_view" "view",
    bindInput "t" "tracker_team" "team" (optional := true),
    bindInput "c" "tracker_item" "context" (optional := true)]
  checks := [sharedViewWrongWorkspace, sharedViewWrongOwner, sharedViewDeleted,
    sharedViewRevisionConflict, sharedViewRevisionExhausted, sharedViewEmptyName,
    sharedViewContextMissing, sharedViewTeamWorkspace, sharedViewTeamDeleted, sharedViewOrderRange,
    sharedViewOrderLowerBound, sharedViewEmptyExpression, planningViewResultKind,
    planningViewTeamScope, planningViewInitiativeScope, planningViewTeamContext,
    planningViewOneScope, planningViewContextKind, planningViewContextWorkspace,
    planningViewContextDeleted,
    check "view_result_kind_changed" "Keep the view's list kind when editing."
      planningViewKeepsListKind]
  effects := [
    .update "v" [("updated_at", f "now"), ("revision", plus "v.revision" (int 1)),
      ("name", f "input.name"), ("description", f "input.description"),
      ("display_order", f "input.display_order"), ("team", f "input.team"),
      ("team_context", f "input.team_context"), ("status", .lit .none), ("priority", .lit .none),
      ("has_due_date", .lit .none), ("subissue", .lit .none), ("expression", f "input.expression"),
      ("result_kind", f "input.result_kind"), ("context_kind", f "c.kind"), ("context", f "c.id")]]

def trackerCreateConvertedProject : Command where
  name := "tracker_create_converted_project"
  params := [refParam "issue" "tracker_item"]
  bindings := [bindInput "i" "tracker_item" "issue", bindField "r" "tracker_root" "i" "root"]
  checks := [inactiveConversionIssue]
  effects := [.update "r" [("next_position", plus "r.next_position" (int 1))],
    .create "project" "tracker_item" [("root", f "r.id"), ("position", f "r.next_position"),
      ("legacy_revision", int 1), ("metadata", str emptyObject), ("deleted", .lit (.bool false)),
      ("created_at", f "now"), ("updated_at", f "now"), ("kind", str "project"),
      ("title", f "i.title"), ("description", f "i.description"), ("priority", f "i.priority"),
      ("status", str "backlog"), ("conversion_source", f "i.id")]]

def trackerPlaceConvertedIssue : Command where
  name := "tracker_place_converted_issue"
  params := [refParam "issue" "tracker_item", refParam "project" "tracker_item", param "title" .str]
  bindings := [bindInput "i" "tracker_item" "issue", bindInput "p" "tracker_item" "project"]
  checks := [inactiveConversionIssue, inactiveConversionProject, missingConversionSource,
    foreignConversionProject, conversionDescendantTitle, missingConversionTitle]
  effects := [
    .update "i" [("parent_id", f "p.id"), ("title", f "input.title"), ("updated_at", f "now")],
    .create "edge" "tracker_placement" [("item", f "i.id"), ("anchor", f "p.id"),
      ("position", f "i.position"), ("direct", .lit (.bool true))]]

def trackerPlaceAttachedConvertedIssue : Command where
  name := "tracker_place_attached_converted_issue"
  params := [refParam "node" "tracker_issue_node", refParam "tree" "tracker_issue_tree",
    refParam "projection" "tracker_parent_filter_link", refParam "project" "tracker_item",
    param "title" .str]
  bindings := [bindInput "n" "tracker_issue_node" "node", bindField "i" "tracker_item" "n" "item",
    bindInput "g" "tracker_issue_tree" "tree",
    bindInput "q" "tracker_parent_filter_link" "projection", bindInput "p" "tracker_item" "project"]
  checks := [notAnActiveIssue, subissueTreeMismatch, subissueTreeLoading, parentFilterTreeChanged,
    parentFilterLinkMismatch, inactiveConversionIssue, inactiveConversionProject,
    missingConversionSource, foreignConversionProject, conversionDescendantTitle,
    missingConversionTitle]
  effects := [
    .update "i" [("parent_id", f "p.id"), ("title", f "input.title"), ("updated_at", f "now")],
    .create "edge" "tracker_placement" [("item", f "i.id"), ("anchor", f "p.id"),
      ("position", f "i.position"), ("direct", .lit (.bool true))],
    .move "n" "parent" (.lit .none),
    .update "g" [("tick", plus "g.tick" (int 1)), ("parent_filter_tick", plus "g.tick" (int 1))],
    .update "q" [("parent_item", .lit .none)]]

def trackerRetireConvertedPlacement : Command where
  name := "tracker_retire_converted_placement"
  params := [refParam "placement" "tracker_placement", refParam "project" "tracker_item"]
  bindings := [bindInput "e" "tracker_placement" "placement",
    bindField "i" "tracker_item" "e" "item", bindInput "p" "tracker_item" "project"]
  checks := [inactiveConvertedIssue, inactiveConversionProject, missingConversionSource,
    foreignConversionProject, conversionPlacementNotMoved, conversionPlacementIsCurrent]
  effects := [.update "e" [("retired", .lit (.bool true))]]

def trackerRetireConvertedPlacementPair : Command where
  name := "tracker_retire_converted_placement_pair"
  params := [refParam "placement" "tracker_placement", refParam "project" "tracker_item",
    refParam "other_placement" "tracker_placement"]
  bindings := [bindInput "e" "tracker_placement" "placement",
    bindField "i" "tracker_item" "e" "item", bindInput "p" "tracker_item" "project",
    bindInput "other" "tracker_placement" "other_placement"]
  checks := [inactiveConvertedIssue, inactiveConversionProject, missingConversionSource,
    foreignConversionProject, conversionPlacementNotMoved, conversionPlacementIsCurrent,
    check "conversion_placement_other_issue" "Choose two old placements of the same issue."
      (eq (f "other.item") (f "e.item")),
    check "conversion_placement_duplicate" "Choose two distinct old placements."
      (neg (eq (f "e.id") (f "other.id"))),
    check "conversion_placement_other_is_current" "Keep the placement in the converted project."
      (neg (eq (f "other.anchor") (f "p.id")))]
  effects := [.update "e" [("retired", .lit (.bool true))],
    .update "other" [("retired", .lit (.bool true))]]

def trackerResolveCommentMention : Command where
  name := "tracker_resolve_comment_mention"
  roles := ["owner"]
  params := [refParam "comment" "tracker_comment", refParam "member" "tracker_member",
    param "comment_revision" .int]
  bindings := [bindInput "c" "tracker_comment" "comment", bindField "i" "tracker_item" "c" "item",
    bindInput "m" "tracker_member" "member"]
  checks := [mentionItemDeleted, mentionCommentDeleted, mentionAuthorOnly, mentionMemberWorkspace,
    mentionRevisionInvalid]
  effects := [
    .create "mention" "tracker_comment_mention" [("comment", f "c.id"), ("item", f "i.id"),
      ("member", f "m.id"), ("user_id", f "m.user_id"),
      ("comment_revision", f "input.comment_revision")]]

def trackerRecordCommentMentionWrite : Command where
  name := "tracker_record_comment_mention_write"
  roles := ["owner"]
  params := [refParam "comment" "tracker_comment", param "request" .text]
  bindings := [bindInput "c" "tracker_comment" "comment", bindField "i" "tracker_item" "c" "item"]
  checks := [mentionItemDeleted, mentionCommentDeleted, mentionAuthorOnly]
  effects := [
    .create "receipt" "tracker_comment_mention_write" [("comment", f "c.id"),
      ("request", f "input.request")]]

def trackerStartMentionSequence : Command where
  name := "tracker_start_mention_sequence"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", param "last_sequence" .int]
  bindings := [bindInput "r" "tracker_root" "root"]
  checks := [
    check "mention_sequence_already_started" "Use the workspace's current notification position."
      (neg (isSet (f "r.mention_sequence"))),
    check "mention_initial_sequence_negative" "Use a nonnegative captured notification position."
      (lt (int (-1)) (f "input.last_sequence"))]
  effects := [.update "r" [("mention_sequence", f "input.last_sequence")]]

def trackerDeliverMentionExistingInboxExistingSubscription : Command where
  name := "tracker_deliver_mention_existing_inbox_existing_subscription"
  roles := ["owner"]
  params := [refParam "comment" "tracker_comment", refParam "member" "tracker_member",
    param "comment_revision" .int, param "entry" .uuid, param "details" .text,
    refParam "inbox" "tracker_inbox", refParam "subscription" "tracker_issue_subscription",
    param "subscription_revision" .int]
  bindings := [bindInput "c" "tracker_comment" "comment", bindField "i" "tracker_item" "c" "item",
    bindInput "m" "tracker_member" "member", bindField "r" "tracker_root" "i" "root",
    bindInput "b" "tracker_inbox" "inbox",
    bindInput "s" "tracker_issue_subscription" "subscription"]
  checks := [mentionItemDeleted, mentionCommentDeleted, mentionAuthorOnly, mentionMemberWorkspace,
    mentionRevisionInvalid, mentionDeliveryRequiresIssue, mentionDeliveryToSelf,
    mentionSequenceMissing, mentionDeliveryWrongRecipient, mentionDeliveryWrongWorkspace,
    mentionDeliveryOperatorIsAuthor, mentionSubscriptionWrongIssue,
    mentionSubscriptionWrongOperator, mentionSubscriptionRevisionInvalid]
  effects := [
    .create "mention" "tracker_comment_mention" [("comment", f "c.id"), ("item", f "i.id"),
      ("member", f "m.id"), ("user_id", f "m.user_id"),
      ("comment_revision", f "input.comment_revision")],
    .create "delivery" "tracker_mention_delivery" [("comment", f "c.id"), ("member", f "m.id"),
      ("inbox", f "b.id"), ("user_id", f "m.user_id")],
    .update "r" [("mention_sequence", plus "r.mention_sequence" (int 1))],
    .create "notice" "tracker_inbox_entry" [("inbox", f "b.id"), ("inbox_id", f "b.id"),
      ("item", f "i.id"), ("item_id", f "i.id"), ("entry", f "input.entry"),
      ("actor_id", f "actor"), ("event_sequence", plus "r.mention_sequence" (int 1)),
      ("kinds", str "[\"comment\"]"), ("details", f "input.details"), ("source", str "comments"),
      ("occurred_at", f "now"), ("visible", .lit (.bool true)), ("kind_comment", .lit (.bool true))],
    .update "s" [("subscribed", .lit (.bool true)),
      ("mention_revision", f "input.subscription_revision"), ("updated_at", f "now")]]

def trackerDeliverMentionExistingInboxNewSubscription : Command where
  name := "tracker_deliver_mention_existing_inbox_new_subscription"
  roles := ["owner"]
  params := [refParam "comment" "tracker_comment", refParam "member" "tracker_member",
    param "comment_revision" .int, param "entry" .uuid, param "details" .text,
    refParam "inbox" "tracker_inbox"]
  bindings := [bindInput "c" "tracker_comment" "comment", bindField "i" "tracker_item" "c" "item",
    bindInput "m" "tracker_member" "member", bindField "r" "tracker_root" "i" "root",
    bindInput "b" "tracker_inbox" "inbox"]
  checks := [mentionItemDeleted, mentionCommentDeleted, mentionAuthorOnly, mentionMemberWorkspace,
    mentionRevisionInvalid, mentionDeliveryRequiresIssue, mentionDeliveryToSelf,
    mentionSequenceMissing, mentionDeliveryWrongRecipient, mentionDeliveryWrongWorkspace,
    mentionDeliveryOperatorIsAuthor]
  effects := [
    .create "mention" "tracker_comment_mention" [("comment", f "c.id"), ("item", f "i.id"),
      ("member", f "m.id"), ("user_id", f "m.user_id"),
      ("comment_revision", f "input.comment_revision")],
    .create "delivery" "tracker_mention_delivery" [("comment", f "c.id"), ("member", f "m.id"),
      ("inbox", f "b.id"), ("user_id", f "m.user_id")],
    .update "r" [("mention_sequence", plus "r.mention_sequence" (int 1))],
    .create "notice" "tracker_inbox_entry" [("inbox", f "b.id"), ("inbox_id", f "b.id"),
      ("item", f "i.id"), ("item_id", f "i.id"), ("entry", f "input.entry"),
      ("actor_id", f "actor"), ("event_sequence", plus "r.mention_sequence" (int 1)),
      ("kinds", str "[\"comment\"]"), ("details", f "input.details"), ("source", str "comments"),
      ("occurred_at", f "now"), ("visible", .lit (.bool true)), ("kind_comment", .lit (.bool true))],
    .create "subscription" "tracker_issue_subscription" [("item", f "i.id"),
      ("subscriber", f "b.operator"), ("subscribed", .lit (.bool true)), ("reason", str "manual"),
      ("mention_revision", int 1), ("updated_at", f "now")]]

def trackerDeliverMentionNewInboxExistingSubscription : Command where
  name := "tracker_deliver_mention_new_inbox_existing_subscription"
  roles := ["owner"]
  params := [refParam "comment" "tracker_comment", refParam "member" "tracker_member",
    param "comment_revision" .int, param "entry" .uuid, param "details" .text,
    refParam "subscription" "tracker_issue_subscription", param "subscription_revision" .int]
  bindings := [bindInput "c" "tracker_comment" "comment", bindField "i" "tracker_item" "c" "item",
    bindInput "m" "tracker_member" "member", bindField "r" "tracker_root" "i" "root",
    bindInput "s" "tracker_issue_subscription" "subscription"]
  checks := [mentionItemDeleted, mentionCommentDeleted, mentionAuthorOnly, mentionMemberWorkspace,
    mentionRevisionInvalid, mentionDeliveryRequiresIssue, mentionDeliveryToSelf,
    mentionSequenceMissing, mentionSubscriptionWrongIssue, mentionSubscriptionWrongMember,
    mentionSubscriptionRevisionInvalid]
  effects := [
    .create "mention" "tracker_comment_mention" [("comment", f "c.id"), ("item", f "i.id"),
      ("member", f "m.id"), ("user_id", f "m.user_id"),
      ("comment_revision", f "input.comment_revision")],
    .create "b" "tracker_inbox" [("root", f "r.id"), ("recipient", f "m.user_id"),
      ("operator", f "m.user_id")],
    .create "delivery" "tracker_mention_delivery" [("comment", f "c.id"), ("member", f "m.id"),
      ("inbox", f "b.id"), ("user_id", f "m.user_id")],
    .update "r" [("mention_sequence", plus "r.mention_sequence" (int 1))],
    .create "notice" "tracker_inbox_entry" [("inbox", f "b.id"), ("inbox_id", f "b.id"),
      ("item", f "i.id"), ("item_id", f "i.id"), ("entry", f "input.entry"),
      ("actor_id", f "actor"), ("event_sequence", plus "r.mention_sequence" (int 1)),
      ("kinds", str "[\"comment\"]"), ("details", f "input.details"), ("source", str "comments"),
      ("occurred_at", f "now"), ("visible", .lit (.bool true)), ("kind_comment", .lit (.bool true))],
    .update "s" [("subscribed", .lit (.bool true)),
      ("mention_revision", f "input.subscription_revision"), ("updated_at", f "now")]]

def trackerDeliverMentionNewInboxNewSubscription : Command where
  name := "tracker_deliver_mention_new_inbox_new_subscription"
  roles := ["owner"]
  params := [refParam "comment" "tracker_comment", refParam "member" "tracker_member",
    param "comment_revision" .int, param "entry" .uuid, param "details" .text]
  bindings := [bindInput "c" "tracker_comment" "comment", bindField "i" "tracker_item" "c" "item",
    bindInput "m" "tracker_member" "member", bindField "r" "tracker_root" "i" "root"]
  checks := [mentionItemDeleted, mentionCommentDeleted, mentionAuthorOnly, mentionMemberWorkspace,
    mentionRevisionInvalid, mentionDeliveryRequiresIssue, mentionDeliveryToSelf,
    mentionSequenceMissing]
  effects := [
    .create "mention" "tracker_comment_mention" [("comment", f "c.id"), ("item", f "i.id"),
      ("member", f "m.id"), ("user_id", f "m.user_id"),
      ("comment_revision", f "input.comment_revision")],
    .create "b" "tracker_inbox" [("root", f "r.id"), ("recipient", f "m.user_id"),
      ("operator", f "m.user_id")],
    .create "delivery" "tracker_mention_delivery" [("comment", f "c.id"), ("member", f "m.id"),
      ("inbox", f "b.id"), ("user_id", f "m.user_id")],
    .update "r" [("mention_sequence", plus "r.mention_sequence" (int 1))],
    .create "notice" "tracker_inbox_entry" [("inbox", f "b.id"), ("inbox_id", f "b.id"),
      ("item", f "i.id"), ("item_id", f "i.id"), ("entry", f "input.entry"),
      ("actor_id", f "actor"), ("event_sequence", plus "r.mention_sequence" (int 1)),
      ("kinds", str "[\"comment\"]"), ("details", f "input.details"), ("source", str "comments"),
      ("occurred_at", f "now"), ("visible", .lit (.bool true)), ("kind_comment", .lit (.bool true))],
    .create "subscription" "tracker_issue_subscription" [("item", f "i.id"),
      ("subscriber", f "b.operator"), ("subscribed", .lit (.bool true)), ("reason", str "manual"),
      ("mention_revision", int 1), ("updated_at", f "now")]]

def commands : List Command := [
  trackerCreatePlanningListView, trackerUpdatePlanningListView, trackerCreateConvertedProject,
  trackerPlaceConvertedIssue, trackerPlaceAttachedConvertedIssue, trackerRetireConvertedPlacement,
  trackerRetireConvertedPlacementPair, trackerResolveCommentMention,
  trackerRecordCommentMentionWrite, trackerStartMentionSequence,
  trackerDeliverMentionExistingInboxExistingSubscription,
  trackerDeliverMentionExistingInboxNewSubscription,
  trackerDeliverMentionNewInboxExistingSubscription, trackerDeliverMentionNewInboxNewSubscription]

/-! ## Conditions -/

def conditions : List Condition := [
  { id := "planning_view_allows_result"
    meaning := "A planning view lists projects or initiatives."
    holds := .expr planningViewAllowsResult
    examples := [{ env := [("input.result_kind", .str "project")], holds := true },
        { env := [("input.result_kind", .str "issue")], holds := false }]
    question := "Is this an eligible list kind?" },
  { id := "only_project_lists_use_team_scope"
    meaning := "A team scope contains projects."
    holds := .expr onlyProjectListsUseTeamScope
    examples := [
        { env := [("input.result_kind", .str "initiative"), ("input.team_context", .bool false)]
          holds := true },
        { env := [("input.result_kind", .str "initiative"), ("input.team_context", .bool true)]
          holds := false }]
    question := "Can this list belong to a team?" },
  { id := "only_project_lists_use_initiative_scope"
    meaning := "An initiative scope contains projects."
    holds := .expr onlyProjectListsUseInitiativeScope
    examples := [
        { env := [("input.result_kind", .str "project"), ("input.context", .str "initiative")]
          holds := true },
        { env := [("input.result_kind", .str "initiative"), ("input.context", .str "initiative")]
          holds := false }]
    question := "Can this list belong to an initiative?" },
  { id := "planning_view_team_matches_scope"
    meaning := "Team scope supplies a team and workspace scope leaves it unset."
    holds := .expr planningViewTeamMatchesScope
    examples := [
        { env := [("input.team_context", .bool true), ("input.team", .str "team")], holds := true },
        { env := [("input.team_context", .bool false), ("input.team", .str "team")]
          holds := false }]
    question := "Does a team accompany the team scope?" },
  { id := "planning_view_has_one_scope"
    meaning := "A planning view has at most one destination."
    holds := .expr planningViewHasOneScope
    examples := [{ env := [("input.team_context", .bool true)], holds := true },
        { env := [("input.team_context", .bool true), ("input.context", .str "initiative")]
          holds := false }]
    question := "Does this view choose a single scope?" },
  { id := "planning_view_context_is_initiative"
    meaning := "A planning destination is an initiative."
    holds := .expr planningViewContextIsInitiative
    examples := [
        { env := [("input.context", .str "initiative"), ("c.kind", .str "initiative")]
          holds := true },
        { env := [("input.context", .str "project"), ("c.kind", .str "project")], holds := false }]
    question := "Does the contextual list belong to an initiative?" },
  { id := "planning_view_context_in_workspace"
    meaning := "A selected initiative belongs to this workspace."
    holds := .expr planningViewContextInWorkspace
    examples := [
        { env := [("input.context", .str "initiative"), ("c.root", .str "workspace"),
              ("r.id", .str "workspace")]
          holds := true },
        { env := [("input.context", .str "initiative"), ("c.root", .str "other"),
              ("r.id", .str "workspace")]
          holds := false }]
    question := "Does the selected initiative belong here?" },
  { id := "planning_view_keeps_list_kind"
    meaning := "Editing preserves the stored list kind."
    holds := .expr planningViewKeepsListKind
    examples := [
        { env := [("input.result_kind", .str "project"), ("v.result_kind", .str "project")]
          holds := true },
        { env := [("input.result_kind", .str "initiative"), ("v.result_kind", .str "project")]
          holds := false }]
    question := "Does this edit keep the existing list kind?" },
  { id := "conversion_source_is_active"
    meaning := "Conversion preserves a live issue."
    holds := .expr trackerEditActiveIssue
    examples := [{ env := [("i.kind", .str "issue"), ("i.deleted", .bool false)], holds := true },
        { env := [("i.kind", .str "issue"), ("i.deleted", .bool true)], holds := false }]
    question := "Is the issue active?" },
  { id := "conversion_project_is_active"
    meaning := "A live project receives the converted items."
    holds := .expr conversionProjectIsActive
    examples := [{ env := [("p.kind", .str "project"), ("p.deleted", .bool false)], holds := true },
        { env := [("p.kind", .str "project"), ("p.deleted", .bool true)], holds := false }]
    question := "Is the destination an active project?" },
  { id := "conversion_project_has_source"
    meaning := "The project records which original issue created it."
    holds := .expr (isSet (f "p.conversion_source"))
    examples := [{ env := [("p.conversion_source", .str "issue")], holds := true },
        { env := [], holds := false }]
    question := "Was this project created from an issue?" },
  { id := "conversion_keeps_workspace"
    meaning := "The move stays in the issue's workspace."
    holds := .expr (eq (f "i.root") (f "p.root"))
    examples := [{ env := [("i.root", .str "root"), ("p.root", .str "root")], holds := true },
        { env := [("i.root", .str "root"), ("p.root", .str "other")], holds := false }]
    question := "Do the issue and project belong to the same workspace?" },
  { id := "conversion_title_is_present"
    meaning := "The converted issue retains a title."
    holds := .expr (fieldIsNot "input.title" "")
    examples := [{ env := [("input.title", .str "Title")], holds := true },
        { env := [("input.title", .str "")], holds := false }]
    question := "Has a nonempty issue title been provided?" },
  { id := "conversion_preserves_descendant_title"
    meaning := "Only the conversion source can be renamed as part of the move."
    holds := .expr conversionPreservesDescendantTitle
    examples := [
        { env := [("i.id", .str "child"), ("p.conversion_source", .str "original"),
              ("i.title", .str "Title"), ("input.title", .str "Title")]
          holds := true },
        { env := [("i.id", .str "child"), ("p.conversion_source", .str "original"),
              ("i.title", .str "Title"), ("input.title", .str "Other")]
          holds := false }]
    question := "Does this move preserve the title where required?" },
  { id := "conversion_issue_moved"
    meaning := "The issue's current parent is the new project."
    holds := .expr (eq (f "i.parent_id") (f "p.id"))
    examples := [{ env := [("i.parent_id", .str "new"), ("p.id", .str "new")], holds := true },
        { env := [("i.parent_id", .str "old"), ("p.id", .str "new")], holds := false }]
    question := "Has the issue moved to the new project?" },
  { id := "conversion_placement_obsolete_e"
    meaning := "The placement belongs to an old anchor."
    holds := .expr (neg (eq (f "e.anchor") (f "p.id")))
    examples := [{ env := [("e.anchor", .str "old"), ("p.id", .str "new")], holds := true },
        { env := [("e.anchor", .str "new"), ("p.id", .str "new")], holds := false }]
    question := "Does this placement precede the conversion?" },
  { id := "conversion_placement_obsolete_other"
    meaning := "The placement belongs to an old anchor."
    holds := .expr (neg (eq (f "other.anchor") (f "p.id")))
    examples := [{ env := [("other.anchor", .str "old"), ("p.id", .str "new")], holds := true },
        { env := [("other.anchor", .str "new"), ("p.id", .str "new")], holds := false }]
    question := "Does this placement precede the conversion?" },
  { id := "conversion_placements_share_issue"
    meaning := "The two old placements belong to the same issue."
    holds := .expr (eq (f "other.item") (f "e.item"))
    examples := [{ env := [("e.item", .str "issue"), ("other.item", .str "issue")], holds := true },
        { env := [("e.item", .str "issue"), ("other.item", .str "different")], holds := false }]
    question := "Do the placements belong to one issue?" },
  { id := "conversion_placements_distinct"
    meaning := "The two placement records are distinct."
    holds := .expr (neg (eq (f "e.id") (f "other.id")))
    examples := [{ env := [("e.id", .str "first"), ("other.id", .str "second")], holds := true },
        { env := [("e.id", .str "first"), ("other.id", .str "first")], holds := false }]
    question := "Are these different placement records?" },
  { id := "mention_item_is_active"
    meaning := "The comment's item is still active."
    holds := .expr (neg (f "i.deleted"))
    examples := [{ env := [("i.deleted", .bool false)], holds := true },
        { env := [("i.deleted", .bool true)], holds := false }]
    question := "Can this item's discussion be used?" },
  { id := "mention_comment_is_active"
    meaning := "The commented text remains visible."
    holds := .expr (neg (f "c.deleted"))
    examples := [{ env := [("c.deleted", .bool false)], holds := true },
        { env := [("c.deleted", .bool true)], holds := false }]
    question := "Is this comment active?" },
  { id := "mention_is_authored_by_actor"
    meaning := "The comment author resolves the recipients."
    holds := .expr (eq (f "c.author_id") (f "actor"))
    examples := [
        { env := [("c.author_id", .str "author"), ("actor", .str "author")], holds := true },
        { env := [("c.author_id", .str "author"), ("actor", .str "other")], holds := false }]
    question := "Did this actor write the comment?" },
  { id := "mention_member_is_in_workspace"
    meaning := "The directory member belongs to the comment's workspace."
    holds := .expr (eq (f "m.root") (f "i.root"))
    examples := [{ env := [("m.root", .str "root"), ("i.root", .str "root")], holds := true },
        { env := [("m.root", .str "other"), ("i.root", .str "root")], holds := false }]
    question := "Is the member in this workspace?" },
  { id := "mention_revision_is_positive"
    meaning := "A resolved mention names a saved comment revision."
    holds := .expr (lt (int 0) (f "input.comment_revision"))
    examples := [{ env := [("input.comment_revision", .int 1)], holds := true },
        { env := [("input.comment_revision", .int 0)], holds := false }]
    question := "Is the comment revision positive?" },
  { id := "mention_sequence_is_ready"
    meaning := "The workspace has a retained notification position."
    holds := .expr (isSet (f "r.mention_sequence"))
    examples := [{ env := [("r.mention_sequence", .int 1)], holds := true },
        { env := [], holds := false }]
    question := "Has the notification position been initialized?" },
  { id := "mention_initial_sequence_valid"
    meaning := "The initial position is nonnegative."
    holds := .expr (lt (int (-1)) (f "input.last_sequence"))
    examples := [{ env := [("input.last_sequence", .int 0)], holds := true },
        { env := [("input.last_sequence", .int (-1))], holds := false }]
    question := "Is the captured position nonnegative?" },
  { id := "mention_delivery_on_issue"
    meaning := "Only issue comments generate a notification."
    holds := .expr (fieldIs "i.kind" "issue")
    examples := [{ env := [("i.kind", .str "issue")], holds := true },
        { env := [("i.kind", .str "project")], holds := false }]
    question := "Does the comment belong to an issue?" },
  { id := "mention_delivery_has_other_member"
    meaning := "A member does not notify themselves."
    holds := .expr (neg (eq (f "m.user_id") (f "actor")))
    examples := [{ env := [("m.user_id", .str "member"), ("actor", .str "author")], holds := true },
        { env := [("m.user_id", .str "author"), ("actor", .str "author")], holds := false }]
    question := "Does the recipient differ from the author?" },
  { id := "mention_delivery_mailbox_matches_member"
    meaning := "The Inbox belongs to the mentioned member."
    holds := .expr (eq (f "b.recipient") (f "m.user_id"))
    examples := [
        { env := [("b.recipient", .str "member"), ("m.user_id", .str "member")], holds := true },
        { env := [("b.recipient", .str "other"), ("m.user_id", .str "member")], holds := false }]
    question := "Does the Inbox belong to the recipient?" },
  { id := "mention_delivery_mailbox_matches_workspace"
    meaning := "The Inbox and issue share a workspace."
    holds := .expr (eq (f "b.root") (f "i.root"))
    examples := [{ env := [("b.root", .str "root"), ("i.root", .str "root")], holds := true },
        { env := [("b.root", .str "other"), ("i.root", .str "root")], holds := false }]
    question := "Does the Inbox belong to this workspace?" },
  { id := "mention_delivery_mailbox_is_other"
    meaning := "A copied Inbox operator does not notify themselves."
    holds := .expr (neg (eq (f "b.operator") (f "actor")))
    examples := [
        { env := [("b.operator", .str "member"), ("actor", .str "author")], holds := true },
        { env := [("b.operator", .str "author"), ("actor", .str "author")], holds := false }]
    question := "Does the Inbox operator differ from the author?" },
  { id := "mention_delivery_subscription_matches_issue"
    meaning := "The subscription belongs to the mentioned issue."
    holds := .expr (eq (f "s.item") (f "i.id"))
    examples := [{ env := [("s.item", .str "issue"), ("i.id", .str "issue")], holds := true },
        { env := [("s.item", .str "other"), ("i.id", .str "issue")], holds := false }]
    question := "Does the subscription belong to this issue?" },
  { id := "mention_delivery_subscription_revision_is_next"
    meaning := "An existing subscription advances beyond its initial revision."
    holds := .expr mentionDeliverySubscriptionRevisionIsNext
    examples := [{ env := [("input.subscription_revision", .int 2)], holds := true },
        { env := [("input.subscription_revision", .int 1)], holds := false }]
    question := "Does the write name a later subscription revision?" },
  { id := "mention_delivery_subscription_matches_member_copied"
    meaning := "The subscription belongs to the recipient account."
    holds := .expr (eq (f "s.subscriber") (f "b.operator"))
    examples := [
        { env := [("s.subscriber", .str "member"), ("b.operator", .str "member")], holds := true },
        { env := [("s.subscriber", .str "other"), ("b.operator", .str "member")], holds := false }]
    question := "Does the subscription belong to the recipient?" },
  { id := "mention_delivery_subscription_matches_member_new"
    meaning := "The subscription belongs to the recipient account."
    holds := .expr (eq (f "s.subscriber") (f "m.user_id"))
    examples := [
        { env := [("s.subscriber", .str "member"), ("m.user_id", .str "member")], holds := true },
        { env := [("s.subscriber", .str "other"), ("m.user_id", .str "member")], holds := false }]
    question := "Does the subscription belong to the recipient?" }]

/-! ## Labels and purposes -/

def notes : List Note := [
  label (.field "tracker_shared_view" "result_kind") "Planning items listed by this view",
  { subject := .command "tracker_create_planning_list_view"
    purpose := "Save a shared project or initiative list with its filters and authorized scope." },
  label (.input "tracker_create_planning_list_view" "root") "Tracker workspace",
  { subject := .input "tracker_create_planning_list_view" "request_hash"
    label := "Original view request fingerprint" },
  label (.input "tracker_create_planning_list_view" "name") "View name",
  label (.input "tracker_create_planning_list_view" "description") "View description",
  { subject := .input "tracker_create_planning_list_view" "display_order"
    label := "View display order"
    unit := some "positions" },
  label (.input "tracker_create_planning_list_view" "team") "Issue team",
  label (.input "tracker_create_planning_list_view" "team_context") "Use a team context",
  label (.input "tracker_create_planning_list_view" "expression") "Validated advanced issue filter",
  label (.input "tracker_create_planning_list_view" "result_kind") "List kind",
  label (.input "tracker_create_planning_list_view" "context") "Optional initiative",
  { subject := .command "tracker_update_planning_list_view"
    purpose := "Save a shared project or initiative list with its filters and authorized scope." },
  label (.input "tracker_update_planning_list_view" "root") "Tracker workspace",
  label (.input "tracker_update_planning_list_view" "view") "Saved issue view",
  { subject := .input "tracker_update_planning_list_view" "expected_revision"
    label := "Last seen view revision"
    unit := some "revisions" },
  { subject := .input "tracker_update_planning_list_view" "request_hash"
    label := "Original view request fingerprint" },
  label (.input "tracker_update_planning_list_view" "name") "View name",
  label (.input "tracker_update_planning_list_view" "description") "View description",
  { subject := .input "tracker_update_planning_list_view" "display_order"
    label := "View display order"
    unit := some "positions" },
  label (.input "tracker_update_planning_list_view" "team") "Issue team",
  label (.input "tracker_update_planning_list_view" "team_context") "Use a team context",
  label (.input "tracker_update_planning_list_view" "expression") "Validated advanced issue filter",
  label (.input "tracker_update_planning_list_view" "result_kind") "List kind",
  label (.input "tracker_update_planning_list_view" "context") "Optional initiative",
  label (.field "tracker_item" "conversion_source") "Original issue that created the project",
  label (.input "tracker_create_converted_project" "issue") "Original issue to convert",
  { subject := .command "tracker_create_converted_project"
    purpose := "Create a project from the original issue's details." },
  label (.input "tracker_place_converted_issue" "issue") "Original or descendant issue",
  label (.input "tracker_place_converted_issue" "project") "Project created from the original issue",
  label (.input "tracker_place_converted_issue" "title") "Title after conversion",
  { subject := .command "tracker_place_converted_issue"
    purpose := "Move the preserved issue to the converted project." },
  { subject := .command "tracker_place_attached_converted_issue"
    purpose := "Move the issue into the converted project and clear its parent issue." },
  label (.input "tracker_place_attached_converted_issue" "node") "Attached issue node",
  label (.input "tracker_place_attached_converted_issue" "tree") "Workspace issue hierarchy",
  label (.input "tracker_place_attached_converted_issue" "projection") "Parent filter link",
  { subject := .input "tracker_place_attached_converted_issue" "project"
    label := "Project created from the original issue" },
  label (.input "tracker_place_attached_converted_issue" "title") "Title after conversion",
  { subject := .command "tracker_retire_converted_placement"
    purpose := "Retire obsolete project and milestone placements after an issue moves." },
  label (.input "tracker_retire_converted_placement" "placement") "Obsolete placement",
  label (.input "tracker_retire_converted_placement" "project") "New converted project",
  { subject := .command "tracker_retire_converted_placement_pair"
    purpose := "Retire obsolete project and milestone placements after an issue moves." },
  label (.input "tracker_retire_converted_placement_pair" "placement") "Obsolete placement",
  label (.input "tracker_retire_converted_placement_pair" "project") "New converted project",
  label (.input "tracker_retire_converted_placement_pair" "other_placement") "Obsolete placement",
  label (.field "tracker_comment_mention" "comment") "Comment carrying the mention",
  label (.field "tracker_comment_mention" "item") "Item carrying the comment",
  label (.field "tracker_comment_mention" "member") "Resolved member",
  label (.field "tracker_comment_mention" "user_id") "Mentioned user identifier",
  label (.field "tracker_comment_mention" "comment_revision") "Comment revision" "revisions",
  label (.field "tracker_comment_mention_write" "comment") "Saved comment",
  label (.field "tracker_comment_mention_write" "request") "Exact mention resolution plan",
  { subject := .command "tracker_resolve_comment_mention"
    purpose := "Retain one eligible mention for a specific version of a comment." },
  { subject := .command "tracker_record_comment_mention_write"
    purpose := "Reproduce the exact mention resolution when a comment save is retried." },
  label (.input "tracker_resolve_comment_mention" "comment") "Saved comment",
  label (.input "tracker_resolve_comment_mention" "member") "Mentioned workspace member",
  { subject := .input "tracker_resolve_comment_mention" "comment_revision"
    label := "Saved comment revision"
    unit := some "revisions" },
  label (.input "tracker_record_comment_mention_write" "comment") "Saved comment",
  label (.input "tracker_record_comment_mention_write" "request") "Exact mention resolution plan",
  label (.field "tracker_root" "mention_sequence") "Last mention notification position" "positions",
  { subject := .field "tracker_issue_subscription" "mention_revision"
    label := "Subscription revision last set by a mention"
    unit := some "revisions" },
  label (.field "tracker_mention_delivery" "comment") "Comment carrying the notification",
  label (.field "tracker_mention_delivery" "member") "Mentioned member",
  label (.field "tracker_mention_delivery" "inbox") "Recipient's Inbox",
  label (.field "tracker_mention_delivery" "user_id") "Mentioned user identifier",
  { subject := .command "tracker_start_mention_sequence"
    purpose := "Continue notification ordering from the captured Inbox." },
  label (.input "tracker_start_mention_sequence" "root") "Workspace",
  { subject := .input "tracker_start_mention_sequence" "last_sequence"
    label := "Last captured notification position"
    unit := some "positions" },
  { subject := .command "tracker_deliver_mention_existing_inbox_existing_subscription"
    purpose := "Resolve a member's first mention and update their Inbox and issue subscription." },
  { subject := .input "tracker_deliver_mention_existing_inbox_existing_subscription" "comment"
    label := "Saved comment" },
  { subject := .input "tracker_deliver_mention_existing_inbox_existing_subscription" "member"
    label := "Mentioned workspace member" },
  { subject := .input "tracker_deliver_mention_existing_inbox_existing_subscription"
        "comment_revision"
    label := "Saved comment revision"
    unit := some "revisions" },
  { subject := .input "tracker_deliver_mention_existing_inbox_existing_subscription" "entry"
    label := "Notification identifier" },
  { subject := .input "tracker_deliver_mention_existing_inbox_existing_subscription" "details"
    label := "Comment notification details" },
  { subject := .input "tracker_deliver_mention_existing_inbox_existing_subscription" "inbox"
    label := "Recipient's Inbox" },
  { subject := .input "tracker_deliver_mention_existing_inbox_existing_subscription" "subscription"
    label := "Recipient's subscription to the issue" },
  { subject := .input "tracker_deliver_mention_existing_inbox_existing_subscription"
        "subscription_revision"
    label := "Next subscription revision"
    unit := some "revisions" },
  { subject := .command "tracker_deliver_mention_existing_inbox_new_subscription"
    purpose := "Resolve a member's first mention and update their Inbox and issue subscription." },
  label (.input "tracker_deliver_mention_existing_inbox_new_subscription" "comment") "Saved comment",
  { subject := .input "tracker_deliver_mention_existing_inbox_new_subscription" "member"
    label := "Mentioned workspace member" },
  { subject := .input "tracker_deliver_mention_existing_inbox_new_subscription" "comment_revision"
    label := "Saved comment revision"
    unit := some "revisions" },
  { subject := .input "tracker_deliver_mention_existing_inbox_new_subscription" "entry"
    label := "Notification identifier" },
  { subject := .input "tracker_deliver_mention_existing_inbox_new_subscription" "details"
    label := "Comment notification details" },
  { subject := .input "tracker_deliver_mention_existing_inbox_new_subscription" "inbox"
    label := "Recipient's Inbox" },
  { subject := .command "tracker_deliver_mention_new_inbox_existing_subscription"
    purpose := "Resolve a member's first mention and update their Inbox and issue subscription." },
  label (.input "tracker_deliver_mention_new_inbox_existing_subscription" "comment") "Saved comment",
  { subject := .input "tracker_deliver_mention_new_inbox_existing_subscription" "member"
    label := "Mentioned workspace member" },
  { subject := .input "tracker_deliver_mention_new_inbox_existing_subscription" "comment_revision"
    label := "Saved comment revision"
    unit := some "revisions" },
  { subject := .input "tracker_deliver_mention_new_inbox_existing_subscription" "entry"
    label := "Notification identifier" },
  { subject := .input "tracker_deliver_mention_new_inbox_existing_subscription" "details"
    label := "Comment notification details" },
  { subject := .input "tracker_deliver_mention_new_inbox_existing_subscription" "subscription"
    label := "Recipient's subscription to the issue" },
  { subject := .input "tracker_deliver_mention_new_inbox_existing_subscription"
        "subscription_revision"
    label := "Next subscription revision"
    unit := some "revisions" },
  { subject := .command "tracker_deliver_mention_new_inbox_new_subscription"
    purpose := "Resolve a member's first mention and update their Inbox and issue subscription." },
  label (.input "tracker_deliver_mention_new_inbox_new_subscription" "comment") "Saved comment",
  { subject := .input "tracker_deliver_mention_new_inbox_new_subscription" "member"
    label := "Mentioned workspace member" },
  { subject := .input "tracker_deliver_mention_new_inbox_new_subscription" "comment_revision"
    label := "Saved comment revision"
    unit := some "revisions" },
  { subject := .input "tracker_deliver_mention_new_inbox_new_subscription" "entry"
    label := "Notification identifier" },
  { subject := .input "tracker_deliver_mention_new_inbox_new_subscription" "details"
    label := "Comment notification details" }]

end Conversion

end Curvier
