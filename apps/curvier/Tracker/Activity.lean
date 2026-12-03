import Tracker.Conversion

/-!
# Mention subscriptions and activity notes

Subscribing mentioned members, activity notes with their own mentions, and subscribing
commenters.
-/

open Memex Memex.KernelApp Memex.KernelAppStd Memex.DerivedTypes

namespace Curvier

/-! Expressions and checks that several commands share. -/

def mentionSubscriptionNoLongerActive : Check :=
  check "mention_subscription_no_longer_active"
    "Reload the issue subscription before delivering the mention."
    (f "s.subscribed")

def activityMentionAuthorOnly : Check :=
  check "activity_mention_author_only" "Deliver mentions in an Activity note you authored."
    (eq (f "n.author_id") (f "actor"))

def commenterRequiresIssue : Check :=
  check "commenter_requires_issue" "Use a comment or note on an issue." (fieldIs "i.kind" "issue")

def commenterItemDeleted : Check :=
  check "commenter_item_deleted" "Use a discussion on an active issue." (neg (f "i.deleted"))

def commenterRequiresAuthor : Check :=
  check "commenter_requires_author" "Subscribe the actor who authored the post."
    (eq (f "a.author_id") (f "actor"))

def commenterWrongIssue : Check :=
  check "commenter_wrong_issue" "Use the author's subscription for this issue."
    (eq (f "s.item") (f "i.id"))

def commenterWrongSubscriber : Check :=
  check "commenter_wrong_subscriber" "Use the author's own subscription."
    (eq (f "s.subscriber") (f "actor"))

def commenterAlreadySubscribed : Check :=
  check "commenter_already_subscribed" "Keep the active subscription." (neg (f "s.subscribed"))

def commenterRevisionInvalid : Check :=
  check "commenter_revision_invalid" "Use the next subscription revision."
    mentionDeliverySubscriptionRevisionIsNext

namespace Activity

/-! ## Record types -/

def trackerActivityNote : RecordType where
  id := "tracker_activity_note"
  fields := [ref "item" "tracker_item", fld "sequence" .int true, fld "author_id" .uuid true,
    fld "body" .markdown true, fld "occurred_at" .timestamp true, fld "request" .text true,
    fld "resolved" .text true]
  uniques := [["sequence"]]
  queryable := ["item", "sequence"]

def trackerActivityMentionDelivery : RecordType where
  id := "tracker_activity_mention_delivery"
  fields := [ref "note" "tracker_activity_note", ref "member" "tracker_member",
    ref "inbox" "tracker_inbox", fld "user_id" .uuid true]
  uniques := [["note", "member"]]
  queryable := ["note", "user_id"]

def types : List RecordType := [trackerActivityNote, trackerActivityMentionDelivery]

/-! ## Commands -/

def trackerDeliverMentionExistingInboxExistingSubscriptionKeep : Command where
  name := "tracker_deliver_mention_existing_inbox_existing_subscription_keep"
  roles := ["owner"]
  params := [refParam "comment" "tracker_comment", refParam "member" "tracker_member",
    param "comment_revision" .int, param "entry" .uuid, param "details" .text,
    refParam "inbox" "tracker_inbox", refParam "subscription" "tracker_issue_subscription"]
  bindings := [bindInput "c" "tracker_comment" "comment", bindField "i" "tracker_item" "c" "item",
    bindInput "m" "tracker_member" "member", bindField "r" "tracker_root" "i" "root",
    bindInput "b" "tracker_inbox" "inbox",
    bindInput "s" "tracker_issue_subscription" "subscription"]
  checks := [mentionItemDeleted, mentionCommentDeleted, mentionAuthorOnly, mentionMemberWorkspace,
    mentionRevisionInvalid, mentionDeliveryRequiresIssue, mentionDeliveryToSelf,
    mentionSequenceMissing, mentionDeliveryWrongRecipient, mentionDeliveryWrongWorkspace,
    mentionDeliveryOperatorIsAuthor, mentionSubscriptionWrongIssue,
    mentionSubscriptionWrongOperator, mentionSubscriptionNoLongerActive]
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
      ("occurred_at", f "now"), ("visible", .lit (.bool true)), ("kind_comment", .lit (.bool true))]]

def trackerDeliverMentionNewInboxExistingSubscriptionKeep : Command where
  name := "tracker_deliver_mention_new_inbox_existing_subscription_keep"
  roles := ["owner"]
  params := [refParam "comment" "tracker_comment", refParam "member" "tracker_member",
    param "comment_revision" .int, param "entry" .uuid, param "details" .text,
    refParam "subscription" "tracker_issue_subscription"]
  bindings := [bindInput "c" "tracker_comment" "comment", bindField "i" "tracker_item" "c" "item",
    bindInput "m" "tracker_member" "member", bindField "r" "tracker_root" "i" "root",
    bindInput "s" "tracker_issue_subscription" "subscription"]
  checks := [mentionItemDeleted, mentionCommentDeleted, mentionAuthorOnly, mentionMemberWorkspace,
    mentionRevisionInvalid, mentionDeliveryRequiresIssue, mentionDeliveryToSelf,
    mentionSequenceMissing, mentionSubscriptionWrongIssue, mentionSubscriptionWrongMember,
    mentionSubscriptionNoLongerActive]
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
      ("occurred_at", f "now"), ("visible", .lit (.bool true)), ("kind_comment", .lit (.bool true))]]

def trackerDeliverMentionExistingInboxNewSubscriptionCopied : Command where
  name := "tracker_deliver_mention_existing_inbox_new_subscription_copied"
  roles := ["owner"]
  params := [refParam "comment" "tracker_comment", refParam "member" "tracker_member",
    param "comment_revision" .int, param "entry" .uuid, param "details" .text,
    refParam "inbox" "tracker_inbox", param "inherited_reason" .str]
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
      ("updated_at", f "now"), ("inherited_reason", f "input.inherited_reason")]]

def trackerDeliverMentionNewInboxNewSubscriptionCopied : Command where
  name := "tracker_deliver_mention_new_inbox_new_subscription_copied"
  roles := ["owner"]
  params := [refParam "comment" "tracker_comment", refParam "member" "tracker_member",
    param "comment_revision" .int, param "entry" .uuid, param "details" .text,
    param "inherited_reason" .str]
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
      ("updated_at", f "now"), ("inherited_reason", f "input.inherited_reason")]]

def trackerStartActivitySequence : Command where
  name := "tracker_start_activity_sequence"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", param "last_sequence" .int]
  bindings := [bindInput "r" "tracker_root" "root"]
  checks := [
    check "activity_sequence_already_started" "Use the current Activity position."
      (neg (isSet (f "r.activity_sequence"))),
    check "activity_sequence_negative" "Use the last nonnegative captured Activity position."
      (lt (int (-1)) (f "input.last_sequence"))]
  effects := [.update "r" [("activity_sequence", f "input.last_sequence")]]

def trackerPostActivityNote : Command where
  name := "tracker_post_activity_note"
  roles := ["owner"]
  params := [refParam "item" "tracker_item", param "body" .markdown, param "request" .text,
    param "resolved" .text]
  bindings := [bindInput "i" "tracker_item" "item", bindField "r" "tracker_root" "i" "root"]
  checks := [check "activity_item_deleted" "Post the note on an active item." (neg (f "i.deleted")),
    check "activity_note_empty" "Enter text for the Activity note." (fieldIsNot "input.body" ""),
    check "activity_sequence_missing" "Initialize Activity from the captured event sequence."
      (isSet (f "r.activity_sequence"))]
  effects := [.update "r" [("activity_sequence", plus "r.activity_sequence" (int 1))],
    .update "i" [("updated_at", f "now")],
    .create "note" "tracker_activity_note" [("item", f "i.id"),
      ("sequence", plus "r.activity_sequence" (int 1)), ("author_id", f "actor"),
      ("body", f "input.body"), ("occurred_at", f "now"), ("request", f "input.request"),
      ("resolved", f "input.resolved")]]

def trackerDeliverActivityMentionExistingInboxExistingSubscription : Command where
  name := "tracker_deliver_activity_mention_existing_inbox_existing_subscription"
  roles := ["owner"]
  params := [refParam "note" "tracker_activity_note", refParam "member" "tracker_member",
    param "entry" .uuid, param "details" .text, refParam "inbox" "tracker_inbox",
    refParam "subscription" "tracker_issue_subscription", param "subscription_revision" .int]
  bindings := [bindInput "n" "tracker_activity_note" "note",
    bindField "i" "tracker_item" "n" "item", bindInput "m" "tracker_member" "member",
    bindField "r" "tracker_root" "i" "root", bindInput "b" "tracker_inbox" "inbox",
    bindInput "s" "tracker_issue_subscription" "subscription"]
  checks := [activityMentionAuthorOnly, mentionItemDeleted, mentionMemberWorkspace,
    mentionDeliveryRequiresIssue, mentionDeliveryToSelf, mentionSequenceMissing,
    mentionDeliveryWrongRecipient, mentionDeliveryWrongWorkspace, mentionDeliveryOperatorIsAuthor,
    mentionSubscriptionWrongIssue, mentionSubscriptionWrongOperator,
    mentionSubscriptionRevisionInvalid]
  effects := [
    .create "delivery" "tracker_activity_mention_delivery" [("note", f "n.id"),
      ("member", f "m.id"), ("inbox", f "b.id"), ("user_id", f "m.user_id")],
    .update "r" [("mention_sequence", plus "r.mention_sequence" (int 1))],
    .create "notice" "tracker_inbox_entry" [("inbox", f "b.id"), ("inbox_id", f "b.id"),
      ("item", f "i.id"), ("item_id", f "i.id"), ("entry", f "input.entry"),
      ("actor_id", f "actor"), ("event_sequence", plus "r.mention_sequence" (int 1)),
      ("kinds", str "[\"comment\"]"), ("details", f "input.details"), ("source", str "planning"),
      ("occurred_at", f "now"), ("visible", .lit (.bool true)), ("kind_comment", .lit (.bool true))],
    .update "s" [("subscribed", .lit (.bool true)),
      ("mention_revision", f "input.subscription_revision"), ("updated_at", f "now")]]

def trackerDeliverActivityMentionExistingInboxNewSubscription : Command where
  name := "tracker_deliver_activity_mention_existing_inbox_new_subscription"
  roles := ["owner"]
  params := [refParam "note" "tracker_activity_note", refParam "member" "tracker_member",
    param "entry" .uuid, param "details" .text, refParam "inbox" "tracker_inbox"]
  bindings := [bindInput "n" "tracker_activity_note" "note",
    bindField "i" "tracker_item" "n" "item", bindInput "m" "tracker_member" "member",
    bindField "r" "tracker_root" "i" "root", bindInput "b" "tracker_inbox" "inbox"]
  checks := [activityMentionAuthorOnly, mentionItemDeleted, mentionMemberWorkspace,
    mentionDeliveryRequiresIssue, mentionDeliveryToSelf, mentionSequenceMissing,
    mentionDeliveryWrongRecipient, mentionDeliveryWrongWorkspace, mentionDeliveryOperatorIsAuthor]
  effects := [
    .create "delivery" "tracker_activity_mention_delivery" [("note", f "n.id"),
      ("member", f "m.id"), ("inbox", f "b.id"), ("user_id", f "m.user_id")],
    .update "r" [("mention_sequence", plus "r.mention_sequence" (int 1))],
    .create "notice" "tracker_inbox_entry" [("inbox", f "b.id"), ("inbox_id", f "b.id"),
      ("item", f "i.id"), ("item_id", f "i.id"), ("entry", f "input.entry"),
      ("actor_id", f "actor"), ("event_sequence", plus "r.mention_sequence" (int 1)),
      ("kinds", str "[\"comment\"]"), ("details", f "input.details"), ("source", str "planning"),
      ("occurred_at", f "now"), ("visible", .lit (.bool true)), ("kind_comment", .lit (.bool true))],
    .create "subscription" "tracker_issue_subscription" [("item", f "i.id"),
      ("subscriber", f "b.operator"), ("subscribed", .lit (.bool true)), ("reason", str "manual"),
      ("mention_revision", int 1), ("updated_at", f "now")]]

def trackerDeliverActivityMentionExistingInboxExistingSubscriptionKeep : Command where
  name := "tracker_deliver_activity_mention_existing_inbox_existing_subscription_keep"
  roles := ["owner"]
  params := [refParam "note" "tracker_activity_note", refParam "member" "tracker_member",
    param "entry" .uuid, param "details" .text, refParam "inbox" "tracker_inbox",
    refParam "subscription" "tracker_issue_subscription"]
  bindings := [bindInput "n" "tracker_activity_note" "note",
    bindField "i" "tracker_item" "n" "item", bindInput "m" "tracker_member" "member",
    bindField "r" "tracker_root" "i" "root", bindInput "b" "tracker_inbox" "inbox",
    bindInput "s" "tracker_issue_subscription" "subscription"]
  checks := [activityMentionAuthorOnly, mentionItemDeleted, mentionMemberWorkspace,
    mentionDeliveryRequiresIssue, mentionDeliveryToSelf, mentionSequenceMissing,
    mentionDeliveryWrongRecipient, mentionDeliveryWrongWorkspace, mentionDeliveryOperatorIsAuthor,
    mentionSubscriptionWrongIssue, mentionSubscriptionWrongOperator,
    mentionSubscriptionNoLongerActive]
  effects := [
    .create "delivery" "tracker_activity_mention_delivery" [("note", f "n.id"),
      ("member", f "m.id"), ("inbox", f "b.id"), ("user_id", f "m.user_id")],
    .update "r" [("mention_sequence", plus "r.mention_sequence" (int 1))],
    .create "notice" "tracker_inbox_entry" [("inbox", f "b.id"), ("inbox_id", f "b.id"),
      ("item", f "i.id"), ("item_id", f "i.id"), ("entry", f "input.entry"),
      ("actor_id", f "actor"), ("event_sequence", plus "r.mention_sequence" (int 1)),
      ("kinds", str "[\"comment\"]"), ("details", f "input.details"), ("source", str "planning"),
      ("occurred_at", f "now"), ("visible", .lit (.bool true)), ("kind_comment", .lit (.bool true))]]

def trackerDeliverActivityMentionExistingInboxNewSubscriptionCopied : Command where
  name := "tracker_deliver_activity_mention_existing_inbox_new_subscription_copied"
  roles := ["owner"]
  params := [refParam "note" "tracker_activity_note", refParam "member" "tracker_member",
    param "entry" .uuid, param "details" .text, refParam "inbox" "tracker_inbox",
    param "inherited_reason" .str]
  bindings := [bindInput "n" "tracker_activity_note" "note",
    bindField "i" "tracker_item" "n" "item", bindInput "m" "tracker_member" "member",
    bindField "r" "tracker_root" "i" "root", bindInput "b" "tracker_inbox" "inbox"]
  checks := [activityMentionAuthorOnly, mentionItemDeleted, mentionMemberWorkspace,
    mentionDeliveryRequiresIssue, mentionDeliveryToSelf, mentionSequenceMissing,
    mentionDeliveryWrongRecipient, mentionDeliveryWrongWorkspace, mentionDeliveryOperatorIsAuthor]
  effects := [
    .create "delivery" "tracker_activity_mention_delivery" [("note", f "n.id"),
      ("member", f "m.id"), ("inbox", f "b.id"), ("user_id", f "m.user_id")],
    .update "r" [("mention_sequence", plus "r.mention_sequence" (int 1))],
    .create "notice" "tracker_inbox_entry" [("inbox", f "b.id"), ("inbox_id", f "b.id"),
      ("item", f "i.id"), ("item_id", f "i.id"), ("entry", f "input.entry"),
      ("actor_id", f "actor"), ("event_sequence", plus "r.mention_sequence" (int 1)),
      ("kinds", str "[\"comment\"]"), ("details", f "input.details"), ("source", str "planning"),
      ("occurred_at", f "now"), ("visible", .lit (.bool true)), ("kind_comment", .lit (.bool true))],
    .create "subscription" "tracker_issue_subscription" [("item", f "i.id"),
      ("subscriber", f "b.operator"), ("subscribed", .lit (.bool true)), ("reason", str "manual"),
      ("updated_at", f "now"), ("inherited_reason", f "input.inherited_reason")]]

def trackerDeliverActivityMentionNewInboxExistingSubscription : Command where
  name := "tracker_deliver_activity_mention_new_inbox_existing_subscription"
  roles := ["owner"]
  params := [refParam "note" "tracker_activity_note", refParam "member" "tracker_member",
    param "entry" .uuid, param "details" .text,
    refParam "subscription" "tracker_issue_subscription", param "subscription_revision" .int]
  bindings := [bindInput "n" "tracker_activity_note" "note",
    bindField "i" "tracker_item" "n" "item", bindInput "m" "tracker_member" "member",
    bindField "r" "tracker_root" "i" "root",
    bindInput "s" "tracker_issue_subscription" "subscription"]
  checks := [activityMentionAuthorOnly, mentionItemDeleted, mentionMemberWorkspace,
    mentionDeliveryRequiresIssue, mentionDeliveryToSelf, mentionSequenceMissing,
    mentionSubscriptionWrongIssue, mentionSubscriptionWrongMember,
    mentionSubscriptionRevisionInvalid]
  effects := [
    .create "b" "tracker_inbox" [("root", f "r.id"), ("recipient", f "m.user_id"),
      ("operator", f "m.user_id")],
    .create "delivery" "tracker_activity_mention_delivery" [("note", f "n.id"),
      ("member", f "m.id"), ("inbox", f "b.id"), ("user_id", f "m.user_id")],
    .update "r" [("mention_sequence", plus "r.mention_sequence" (int 1))],
    .create "notice" "tracker_inbox_entry" [("inbox", f "b.id"), ("inbox_id", f "b.id"),
      ("item", f "i.id"), ("item_id", f "i.id"), ("entry", f "input.entry"),
      ("actor_id", f "actor"), ("event_sequence", plus "r.mention_sequence" (int 1)),
      ("kinds", str "[\"comment\"]"), ("details", f "input.details"), ("source", str "planning"),
      ("occurred_at", f "now"), ("visible", .lit (.bool true)), ("kind_comment", .lit (.bool true))],
    .update "s" [("subscribed", .lit (.bool true)),
      ("mention_revision", f "input.subscription_revision"), ("updated_at", f "now")]]

def trackerDeliverActivityMentionNewInboxNewSubscription : Command where
  name := "tracker_deliver_activity_mention_new_inbox_new_subscription"
  roles := ["owner"]
  params := [refParam "note" "tracker_activity_note", refParam "member" "tracker_member",
    param "entry" .uuid, param "details" .text]
  bindings := [bindInput "n" "tracker_activity_note" "note",
    bindField "i" "tracker_item" "n" "item", bindInput "m" "tracker_member" "member",
    bindField "r" "tracker_root" "i" "root"]
  checks := [activityMentionAuthorOnly, mentionItemDeleted, mentionMemberWorkspace,
    mentionDeliveryRequiresIssue, mentionDeliveryToSelf, mentionSequenceMissing]
  effects := [
    .create "b" "tracker_inbox" [("root", f "r.id"), ("recipient", f "m.user_id"),
      ("operator", f "m.user_id")],
    .create "delivery" "tracker_activity_mention_delivery" [("note", f "n.id"),
      ("member", f "m.id"), ("inbox", f "b.id"), ("user_id", f "m.user_id")],
    .update "r" [("mention_sequence", plus "r.mention_sequence" (int 1))],
    .create "notice" "tracker_inbox_entry" [("inbox", f "b.id"), ("inbox_id", f "b.id"),
      ("item", f "i.id"), ("item_id", f "i.id"), ("entry", f "input.entry"),
      ("actor_id", f "actor"), ("event_sequence", plus "r.mention_sequence" (int 1)),
      ("kinds", str "[\"comment\"]"), ("details", f "input.details"), ("source", str "planning"),
      ("occurred_at", f "now"), ("visible", .lit (.bool true)), ("kind_comment", .lit (.bool true))],
    .create "subscription" "tracker_issue_subscription" [("item", f "i.id"),
      ("subscriber", f "b.operator"), ("subscribed", .lit (.bool true)), ("reason", str "manual"),
      ("mention_revision", int 1), ("updated_at", f "now")]]

def trackerDeliverActivityMentionNewInboxExistingSubscriptionKeep : Command where
  name := "tracker_deliver_activity_mention_new_inbox_existing_subscription_keep"
  roles := ["owner"]
  params := [refParam "note" "tracker_activity_note", refParam "member" "tracker_member",
    param "entry" .uuid, param "details" .text,
    refParam "subscription" "tracker_issue_subscription"]
  bindings := [bindInput "n" "tracker_activity_note" "note",
    bindField "i" "tracker_item" "n" "item", bindInput "m" "tracker_member" "member",
    bindField "r" "tracker_root" "i" "root",
    bindInput "s" "tracker_issue_subscription" "subscription"]
  checks := [activityMentionAuthorOnly, mentionItemDeleted, mentionMemberWorkspace,
    mentionDeliveryRequiresIssue, mentionDeliveryToSelf, mentionSequenceMissing,
    mentionSubscriptionWrongIssue, mentionSubscriptionWrongMember,
    mentionSubscriptionNoLongerActive]
  effects := [
    .create "b" "tracker_inbox" [("root", f "r.id"), ("recipient", f "m.user_id"),
      ("operator", f "m.user_id")],
    .create "delivery" "tracker_activity_mention_delivery" [("note", f "n.id"),
      ("member", f "m.id"), ("inbox", f "b.id"), ("user_id", f "m.user_id")],
    .update "r" [("mention_sequence", plus "r.mention_sequence" (int 1))],
    .create "notice" "tracker_inbox_entry" [("inbox", f "b.id"), ("inbox_id", f "b.id"),
      ("item", f "i.id"), ("item_id", f "i.id"), ("entry", f "input.entry"),
      ("actor_id", f "actor"), ("event_sequence", plus "r.mention_sequence" (int 1)),
      ("kinds", str "[\"comment\"]"), ("details", f "input.details"), ("source", str "planning"),
      ("occurred_at", f "now"), ("visible", .lit (.bool true)), ("kind_comment", .lit (.bool true))]]

def trackerDeliverActivityMentionNewInboxNewSubscriptionCopied : Command where
  name := "tracker_deliver_activity_mention_new_inbox_new_subscription_copied"
  roles := ["owner"]
  params := [refParam "note" "tracker_activity_note", refParam "member" "tracker_member",
    param "entry" .uuid, param "details" .text, param "inherited_reason" .str]
  bindings := [bindInput "n" "tracker_activity_note" "note",
    bindField "i" "tracker_item" "n" "item", bindInput "m" "tracker_member" "member",
    bindField "r" "tracker_root" "i" "root"]
  checks := [activityMentionAuthorOnly, mentionItemDeleted, mentionMemberWorkspace,
    mentionDeliveryRequiresIssue, mentionDeliveryToSelf, mentionSequenceMissing]
  effects := [
    .create "b" "tracker_inbox" [("root", f "r.id"), ("recipient", f "m.user_id"),
      ("operator", f "m.user_id")],
    .create "delivery" "tracker_activity_mention_delivery" [("note", f "n.id"),
      ("member", f "m.id"), ("inbox", f "b.id"), ("user_id", f "m.user_id")],
    .update "r" [("mention_sequence", plus "r.mention_sequence" (int 1))],
    .create "notice" "tracker_inbox_entry" [("inbox", f "b.id"), ("inbox_id", f "b.id"),
      ("item", f "i.id"), ("item_id", f "i.id"), ("entry", f "input.entry"),
      ("actor_id", f "actor"), ("event_sequence", plus "r.mention_sequence" (int 1)),
      ("kinds", str "[\"comment\"]"), ("details", f "input.details"), ("source", str "planning"),
      ("occurred_at", f "now"), ("visible", .lit (.bool true)), ("kind_comment", .lit (.bool true))],
    .create "subscription" "tracker_issue_subscription" [("item", f "i.id"),
      ("subscriber", f "b.operator"), ("subscribed", .lit (.bool true)), ("reason", str "manual"),
      ("updated_at", f "now"), ("inherited_reason", f "input.inherited_reason")]]

def trackerSubscribeCommenterNoteResume : Command where
  name := "tracker_subscribe_commenter_note_resume"
  roles := ["owner"]
  params := [refParam "authored" "tracker_activity_note",
    refParam "subscription" "tracker_issue_subscription", param "subscription_revision" .int]
  bindings := [bindInput "a" "tracker_activity_note" "authored",
    bindField "i" "tracker_item" "a" "item",
    bindInput "s" "tracker_issue_subscription" "subscription"]
  checks := [commenterRequiresIssue, commenterItemDeleted, commenterRequiresAuthor,
    commenterWrongIssue, commenterWrongSubscriber, commenterAlreadySubscribed,
    commenterRevisionInvalid]
  effects := [
    .update "s" [("subscribed", .lit (.bool true)), ("updated_at", f "now"),
      ("commenter_revision", f "input.subscription_revision")]]

def trackerSubscribeCommenterNoteStart : Command where
  name := "tracker_subscribe_commenter_note_start"
  roles := ["owner"]
  params := [refParam "authored" "tracker_activity_note", param "subscriber_reason" .str]
  bindings := [bindInput "a" "tracker_activity_note" "authored",
    bindField "i" "tracker_item" "a" "item"]
  checks := [commenterRequiresIssue, commenterItemDeleted, commenterRequiresAuthor]
  effects := [
    .create "subscription" "tracker_issue_subscription" [("item", f "i.id"),
      ("subscriber", f "actor"), ("subscribed", .lit (.bool true)), ("reason", str "manual"),
      ("inherited_reason", f "input.subscriber_reason"), ("updated_at", f "now")]]

def trackerSubscribeCommenterThreadResume : Command where
  name := "tracker_subscribe_commenter_thread_resume"
  roles := ["owner"]
  params := [refParam "authored" "tracker_comment",
    refParam "subscription" "tracker_issue_subscription", param "subscription_revision" .int]
  bindings := [bindInput "a" "tracker_comment" "authored", bindField "i" "tracker_item" "a" "item",
    bindInput "s" "tracker_issue_subscription" "subscription"]
  checks := [commenterRequiresIssue, commenterItemDeleted, commenterRequiresAuthor,
    commenterWrongIssue, commenterWrongSubscriber, commenterAlreadySubscribed,
    commenterRevisionInvalid]
  effects := [
    .update "s" [("subscribed", .lit (.bool true)), ("updated_at", f "now"),
      ("commenter_revision", f "input.subscription_revision")]]

def trackerSubscribeCommenterThreadStart : Command where
  name := "tracker_subscribe_commenter_thread_start"
  roles := ["owner"]
  params := [refParam "authored" "tracker_comment", param "subscriber_reason" .str]
  bindings := [bindInput "a" "tracker_comment" "authored", bindField "i" "tracker_item" "a" "item"]
  checks := [commenterRequiresIssue, commenterItemDeleted, commenterRequiresAuthor]
  effects := [
    .create "subscription" "tracker_issue_subscription" [("item", f "i.id"),
      ("subscriber", f "actor"), ("subscribed", .lit (.bool true)), ("reason", str "manual"),
      ("inherited_reason", f "input.subscriber_reason"), ("updated_at", f "now")]]

def commands : List Command := [
  trackerDeliverMentionExistingInboxExistingSubscriptionKeep,
  trackerDeliverMentionNewInboxExistingSubscriptionKeep,
  trackerDeliverMentionExistingInboxNewSubscriptionCopied,
  trackerDeliverMentionNewInboxNewSubscriptionCopied, trackerStartActivitySequence,
  trackerPostActivityNote, trackerDeliverActivityMentionExistingInboxExistingSubscription,
  trackerDeliverActivityMentionExistingInboxNewSubscription,
  trackerDeliverActivityMentionExistingInboxExistingSubscriptionKeep,
  trackerDeliverActivityMentionExistingInboxNewSubscriptionCopied,
  trackerDeliverActivityMentionNewInboxExistingSubscription,
  trackerDeliverActivityMentionNewInboxNewSubscription,
  trackerDeliverActivityMentionNewInboxExistingSubscriptionKeep,
  trackerDeliverActivityMentionNewInboxNewSubscriptionCopied, trackerSubscribeCommenterNoteResume,
  trackerSubscribeCommenterNoteStart, trackerSubscribeCommenterThreadResume,
  trackerSubscribeCommenterThreadStart]

/-! ## Conditions -/

def conditions : List Condition := [
  { id := "mention_keeps_an_active_subscription"
    meaning := "Delivery preserves only a subscription that is still active."
    holds := .expr (f "s.subscribed")
    examples := [{ env := [("s.subscribed", .bool true)], holds := true },
        { env := [("s.subscribed", .bool false)], holds := false }]
    question := "Is the existing subscription still active?" },
  { id := "activity_note_has_sequence"
    meaning := "Native Activity follows the captured event order."
    holds := .expr (isSet (f "r.activity_sequence"))
    examples := [{ env := [("r.activity_sequence", .int 1)], holds := true },
        { env := [], holds := false }]
    question := "Was the event position initialized?" },
  { id := "activity_note_initial_sequence_valid"
    meaning := "The capture starts at a nonnegative position."
    holds := .expr (lt (int (-1)) (f "input.last_sequence"))
    examples := [{ env := [("input.last_sequence", .int 0)], holds := true },
        { env := [("input.last_sequence", .int (-1))], holds := false }]
    question := "Is the capture position nonnegative?" },
  { id := "activity_note_contains_text"
    meaning := "The note must contain text."
    holds := .expr (fieldIsNot "input.body" "")
    examples := [{ env := [("input.body", .str "a note")], holds := true },
        { env := [("input.body", .str "")], holds := false }]
    question := "Is there text in the note?" },
  { id := "activity_mention_actor_is_author"
    meaning := "The actor delivers mentions from their own note."
    holds := .expr (eq (f "n.author_id") (f "actor"))
    examples := [
        { env := [("n.author_id", .str "author"), ("actor", .str "author")], holds := true },
        { env := [("n.author_id", .str "author"), ("actor", .str "other")], holds := false }]
    question := "Did this actor post the note?" },
  { id := "commenter_is_authenticated_author"
    meaning := "The current actor authored the post."
    holds := .expr (eq (f "a.author_id") (f "actor"))
    examples := [
        { env := [("a.author_id", .str "author"), ("actor", .str "author")], holds := true },
        { env := [("a.author_id", .str "author"), ("actor", .str "other")], holds := false }]
    question := "Did the current actor write this?" },
  { id := "commenter_subscription_belongs_to_actor"
    meaning := "The existing subscription belongs to the author."
    holds := .expr (eq (f "s.subscriber") (f "actor"))
    examples := [
        { env := [("s.subscriber", .str "author"), ("actor", .str "author")], holds := true },
        { env := [("s.subscriber", .str "other"), ("actor", .str "author")], holds := false }]
    question := "Does the author own the subscription?" },
  { id := "commenter_subscription_is_inactive"
    meaning := "An inactive subscription can be resumed by a new post."
    holds := .expr (neg (f "s.subscribed"))
    examples := [{ env := [("s.subscribed", .bool false)], holds := true },
        { env := [("s.subscribed", .bool true)], holds := false }]
    question := "Is the subscription inactive?" }]

/-! ## Labels and purposes -/

def notes : List Note := [
  { subject := .field "tracker_issue_subscription" "inherited_reason"
    label := "Active subscription reason from the copied tracker" },
  { subject := .command "tracker_deliver_mention_existing_inbox_existing_subscription_keep"
    purpose := "Deliver an issue mention and keep the active subscription reason." },
  { subject := .input "tracker_deliver_mention_existing_inbox_existing_subscription_keep" "comment"
    label := "Saved comment" },
  { subject := .input "tracker_deliver_mention_existing_inbox_existing_subscription_keep" "member"
    label := "Mentioned workspace member" },
  { subject := .input "tracker_deliver_mention_existing_inbox_existing_subscription_keep"
        "comment_revision"
    label := "Saved comment revision"
    unit := some "revisions" },
  { subject := .input "tracker_deliver_mention_existing_inbox_existing_subscription_keep" "entry"
    label := "Notification identifier" },
  { subject := .input "tracker_deliver_mention_existing_inbox_existing_subscription_keep" "details"
    label := "Comment notification details" },
  { subject := .input "tracker_deliver_mention_existing_inbox_existing_subscription_keep" "inbox"
    label := "Recipient's Inbox" },
  { subject := .input "tracker_deliver_mention_existing_inbox_existing_subscription_keep"
        "subscription"
    label := "Recipient's subscription to the issue" },
  { subject := .command "tracker_deliver_mention_new_inbox_existing_subscription_keep"
    purpose := "Deliver an issue mention and keep the active subscription reason." },
  { subject := .input "tracker_deliver_mention_new_inbox_existing_subscription_keep" "comment"
    label := "Saved comment" },
  { subject := .input "tracker_deliver_mention_new_inbox_existing_subscription_keep" "member"
    label := "Mentioned workspace member" },
  { subject := .input "tracker_deliver_mention_new_inbox_existing_subscription_keep"
        "comment_revision"
    label := "Saved comment revision"
    unit := some "revisions" },
  { subject := .input "tracker_deliver_mention_new_inbox_existing_subscription_keep" "entry"
    label := "Notification identifier" },
  { subject := .input "tracker_deliver_mention_new_inbox_existing_subscription_keep" "details"
    label := "Comment notification details" },
  { subject := .input "tracker_deliver_mention_new_inbox_existing_subscription_keep" "subscription"
    label := "Recipient's subscription to the issue" },
  { subject := .command "tracker_deliver_mention_existing_inbox_new_subscription_copied"
    purpose := "Deliver an issue mention and keep the active subscription reason." },
  { subject := .input "tracker_deliver_mention_existing_inbox_new_subscription_copied" "comment"
    label := "Saved comment" },
  { subject := .input "tracker_deliver_mention_existing_inbox_new_subscription_copied" "member"
    label := "Mentioned workspace member" },
  { subject := .input "tracker_deliver_mention_existing_inbox_new_subscription_copied"
        "comment_revision"
    label := "Saved comment revision"
    unit := some "revisions" },
  { subject := .input "tracker_deliver_mention_existing_inbox_new_subscription_copied" "entry"
    label := "Notification identifier" },
  { subject := .input "tracker_deliver_mention_existing_inbox_new_subscription_copied" "details"
    label := "Comment notification details" },
  { subject := .input "tracker_deliver_mention_existing_inbox_new_subscription_copied" "inbox"
    label := "Recipient's Inbox" },
  { subject := .input "tracker_deliver_mention_existing_inbox_new_subscription_copied"
        "inherited_reason"
    label := "Original active subscription reason" },
  { subject := .command "tracker_deliver_mention_new_inbox_new_subscription_copied"
    purpose := "Deliver an issue mention and keep the active subscription reason." },
  { subject := .input "tracker_deliver_mention_new_inbox_new_subscription_copied" "comment"
    label := "Saved comment" },
  { subject := .input "tracker_deliver_mention_new_inbox_new_subscription_copied" "member"
    label := "Mentioned workspace member" },
  { subject := .input "tracker_deliver_mention_new_inbox_new_subscription_copied" "comment_revision"
    label := "Saved comment revision"
    unit := some "revisions" },
  { subject := .input "tracker_deliver_mention_new_inbox_new_subscription_copied" "entry"
    label := "Notification identifier" },
  { subject := .input "tracker_deliver_mention_new_inbox_new_subscription_copied" "details"
    label := "Comment notification details" },
  { subject := .input "tracker_deliver_mention_new_inbox_new_subscription_copied" "inherited_reason"
    label := "Original active subscription reason" },
  label (.field "tracker_root" "activity_sequence") "Latest Activity position" "positions",
  label (.field "tracker_activity_note" "item") "Item with the note",
  label (.field "tracker_activity_note" "sequence") "Activity event position" "positions",
  label (.field "tracker_activity_note" "author_id") "Note author",
  label (.field "tracker_activity_note" "body") "Saved Activity note",
  label (.field "tracker_activity_note" "occurred_at") "When the note was posted",
  label (.field "tracker_activity_note" "request") "Exact note request and item snapshot",
  label (.field "tracker_activity_note" "resolved") "Resolved note mentions",
  { subject := .command "tracker_start_activity_sequence"
    purpose := "Continue Activity event positions after the copied history." },
  label (.input "tracker_start_activity_sequence" "root") "Tracker workspace",
  { subject := .input "tracker_start_activity_sequence" "last_sequence"
    label := "Last captured Activity position"
    unit := some "positions" },
  { subject := .command "tracker_post_activity_note"
    purpose := "Post an immutable Activity note and advance the item revision atomically." },
  label (.input "tracker_post_activity_note" "item") "Item receiving the note",
  label (.input "tracker_post_activity_note" "body") "Activity note markdown",
  label (.input "tracker_post_activity_note" "request") "Exact note request and item snapshot",
  label (.input "tracker_post_activity_note" "resolved") "Resolved note mentions",
  label (.field "tracker_activity_mention_delivery" "note") "Note with the mention",
  label (.field "tracker_activity_mention_delivery" "member") "Mentioned member",
  label (.field "tracker_activity_mention_delivery" "inbox") "Recipient Inbox",
  label (.field "tracker_activity_mention_delivery" "user_id") "Mentioned user",
  { subject := .command "tracker_deliver_activity_mention_existing_inbox_existing_subscription"
    purpose := "Deliver an Activity note mention and respect the recipient's subscription." },
  { subject := .input "tracker_deliver_activity_mention_existing_inbox_existing_subscription" "note"
    label := "Saved Activity note" },
  { subject := .input "tracker_deliver_activity_mention_existing_inbox_existing_subscription"
        "member"
    label := "Mentioned workspace member" },
  { subject := .input "tracker_deliver_activity_mention_existing_inbox_existing_subscription"
        "entry"
    label := "Notification identifier" },
  { subject := .input "tracker_deliver_activity_mention_existing_inbox_existing_subscription"
        "details"
    label := "Comment notification details" },
  { subject := .input "tracker_deliver_activity_mention_existing_inbox_existing_subscription"
        "inbox"
    label := "Recipient's Inbox" },
  { subject := .input "tracker_deliver_activity_mention_existing_inbox_existing_subscription"
        "subscription"
    label := "Recipient's subscription to the issue" },
  { subject := .input "tracker_deliver_activity_mention_existing_inbox_existing_subscription"
        "subscription_revision"
    label := "Next subscription revision"
    unit := some "revisions" },
  { subject := .command "tracker_deliver_activity_mention_existing_inbox_new_subscription"
    purpose := "Deliver an Activity note mention and respect the recipient's subscription." },
  { subject := .input "tracker_deliver_activity_mention_existing_inbox_new_subscription" "note"
    label := "Saved Activity note" },
  { subject := .input "tracker_deliver_activity_mention_existing_inbox_new_subscription" "member"
    label := "Mentioned workspace member" },
  { subject := .input "tracker_deliver_activity_mention_existing_inbox_new_subscription" "entry"
    label := "Notification identifier" },
  { subject := .input "tracker_deliver_activity_mention_existing_inbox_new_subscription" "details"
    label := "Comment notification details" },
  { subject := .input "tracker_deliver_activity_mention_existing_inbox_new_subscription" "inbox"
    label := "Recipient's Inbox" },
  { subject := .command "tracker_deliver_activity_mention_existing_inbox_existing_subscription_keep"
    purpose := "Deliver an Activity note mention and respect the recipient's subscription." },
  { subject := .input "tracker_deliver_activity_mention_existing_inbox_existing_subscription_keep"
        "note"
    label := "Saved Activity note" },
  { subject := .input "tracker_deliver_activity_mention_existing_inbox_existing_subscription_keep"
        "member"
    label := "Mentioned workspace member" },
  { subject := .input "tracker_deliver_activity_mention_existing_inbox_existing_subscription_keep"
        "entry"
    label := "Notification identifier" },
  { subject := .input "tracker_deliver_activity_mention_existing_inbox_existing_subscription_keep"
        "details"
    label := "Comment notification details" },
  { subject := .input "tracker_deliver_activity_mention_existing_inbox_existing_subscription_keep"
        "inbox"
    label := "Recipient's Inbox" },
  { subject := .input "tracker_deliver_activity_mention_existing_inbox_existing_subscription_keep"
        "subscription"
    label := "Recipient's subscription to the issue" },
  { subject := .command "tracker_deliver_activity_mention_existing_inbox_new_subscription_copied"
    purpose := "Deliver an Activity note mention and respect the recipient's subscription." },
  { subject := .input "tracker_deliver_activity_mention_existing_inbox_new_subscription_copied"
        "note"
    label := "Saved Activity note" },
  { subject := .input "tracker_deliver_activity_mention_existing_inbox_new_subscription_copied"
        "member"
    label := "Mentioned workspace member" },
  { subject := .input "tracker_deliver_activity_mention_existing_inbox_new_subscription_copied"
        "entry"
    label := "Notification identifier" },
  { subject := .input "tracker_deliver_activity_mention_existing_inbox_new_subscription_copied"
        "details"
    label := "Comment notification details" },
  { subject := .input "tracker_deliver_activity_mention_existing_inbox_new_subscription_copied"
        "inbox"
    label := "Recipient's Inbox" },
  { subject := .input "tracker_deliver_activity_mention_existing_inbox_new_subscription_copied"
        "inherited_reason"
    label := "Original active subscription reason" },
  { subject := .command "tracker_deliver_activity_mention_new_inbox_existing_subscription"
    purpose := "Deliver an Activity note mention and respect the recipient's subscription." },
  { subject := .input "tracker_deliver_activity_mention_new_inbox_existing_subscription" "note"
    label := "Saved Activity note" },
  { subject := .input "tracker_deliver_activity_mention_new_inbox_existing_subscription" "member"
    label := "Mentioned workspace member" },
  { subject := .input "tracker_deliver_activity_mention_new_inbox_existing_subscription" "entry"
    label := "Notification identifier" },
  { subject := .input "tracker_deliver_activity_mention_new_inbox_existing_subscription" "details"
    label := "Comment notification details" },
  { subject := .input "tracker_deliver_activity_mention_new_inbox_existing_subscription"
        "subscription"
    label := "Recipient's subscription to the issue" },
  { subject := .input "tracker_deliver_activity_mention_new_inbox_existing_subscription"
        "subscription_revision"
    label := "Next subscription revision"
    unit := some "revisions" },
  { subject := .command "tracker_deliver_activity_mention_new_inbox_new_subscription"
    purpose := "Deliver an Activity note mention and respect the recipient's subscription." },
  { subject := .input "tracker_deliver_activity_mention_new_inbox_new_subscription" "note"
    label := "Saved Activity note" },
  { subject := .input "tracker_deliver_activity_mention_new_inbox_new_subscription" "member"
    label := "Mentioned workspace member" },
  { subject := .input "tracker_deliver_activity_mention_new_inbox_new_subscription" "entry"
    label := "Notification identifier" },
  { subject := .input "tracker_deliver_activity_mention_new_inbox_new_subscription" "details"
    label := "Comment notification details" },
  { subject := .command "tracker_deliver_activity_mention_new_inbox_existing_subscription_keep"
    purpose := "Deliver an Activity note mention and respect the recipient's subscription." },
  { subject := .input "tracker_deliver_activity_mention_new_inbox_existing_subscription_keep" "note"
    label := "Saved Activity note" },
  { subject := .input "tracker_deliver_activity_mention_new_inbox_existing_subscription_keep"
        "member"
    label := "Mentioned workspace member" },
  { subject := .input "tracker_deliver_activity_mention_new_inbox_existing_subscription_keep"
        "entry"
    label := "Notification identifier" },
  { subject := .input "tracker_deliver_activity_mention_new_inbox_existing_subscription_keep"
        "details"
    label := "Comment notification details" },
  { subject := .input "tracker_deliver_activity_mention_new_inbox_existing_subscription_keep"
        "subscription"
    label := "Recipient's subscription to the issue" },
  { subject := .command "tracker_deliver_activity_mention_new_inbox_new_subscription_copied"
    purpose := "Deliver an Activity note mention and respect the recipient's subscription." },
  { subject := .input "tracker_deliver_activity_mention_new_inbox_new_subscription_copied" "note"
    label := "Saved Activity note" },
  { subject := .input "tracker_deliver_activity_mention_new_inbox_new_subscription_copied" "member"
    label := "Mentioned workspace member" },
  { subject := .input "tracker_deliver_activity_mention_new_inbox_new_subscription_copied" "entry"
    label := "Notification identifier" },
  { subject := .input "tracker_deliver_activity_mention_new_inbox_new_subscription_copied" "details"
    label := "Comment notification details" },
  { subject := .input "tracker_deliver_activity_mention_new_inbox_new_subscription_copied"
        "inherited_reason"
    label := "Original active subscription reason" },
  { subject := .field "tracker_issue_subscription" "commenter_revision"
    label := "Revision restored by posting on the issue"
    unit := some "revisions" },
  { subject := .command "tracker_subscribe_commenter_note_resume"
    purpose := "Subscribe the author of a new post on an issue." },
  { subject := .input "tracker_subscribe_commenter_note_resume" "authored"
    label := "Newly saved comment or Activity note" },
  { subject := .input "tracker_subscribe_commenter_note_resume" "subscription"
    label := "Author's inactive subscription" },
  { subject := .input "tracker_subscribe_commenter_note_resume" "subscription_revision"
    label := "Next subscription revision"
    unit := some "revisions" },
  { subject := .command "tracker_subscribe_commenter_note_start"
    purpose := "Subscribe the author of a new post on an issue." },
  { subject := .input "tracker_subscribe_commenter_note_start" "authored"
    label := "Newly saved comment or Activity note" },
  { subject := .input "tracker_subscribe_commenter_note_start" "subscriber_reason"
    label := "Commenter or copied active subscription reason" },
  { subject := .command "tracker_subscribe_commenter_thread_resume"
    purpose := "Subscribe the author of a new post on an issue." },
  { subject := .input "tracker_subscribe_commenter_thread_resume" "authored"
    label := "Newly saved comment or Activity note" },
  { subject := .input "tracker_subscribe_commenter_thread_resume" "subscription"
    label := "Author's inactive subscription" },
  { subject := .input "tracker_subscribe_commenter_thread_resume" "subscription_revision"
    label := "Next subscription revision"
    unit := some "revisions" },
  { subject := .command "tracker_subscribe_commenter_thread_start"
    purpose := "Subscribe the author of a new post on an issue." },
  { subject := .input "tracker_subscribe_commenter_thread_start" "authored"
    label := "Newly saved comment or Activity note" },
  { subject := .input "tracker_subscribe_commenter_thread_start" "subscriber_reason"
    label := "Commenter or copied active subscription reason" }]

end Activity

end Curvier
