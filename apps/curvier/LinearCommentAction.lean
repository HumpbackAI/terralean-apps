import LinearGroupedBoard
import Memex.KernelAppActions

/-! Post and edit comments through declared actions.

A member's comment on an issue used to be a batch the shell built: add the comment,
record its bookkeeping, start or resume the author's subscription. The bookkeeping and
subscription commands allow owners only, so every member's comment on an issue was refused.

`post_issue_comment` declares that recipe. Its bookkeeping and subscription steps are new
commands scoped to the author: each keeps every check of the owner command it copies (the
comment and the subscription are the caller's own) and allows every role. The action owns
them, so they run only as its steps: sent alone or in a batch the caller builds, they are
refused. The owner commands stay as they were for the mention and Activity paths.

Mentions had the same flaw: resolving a mention and delivering it allowed owners only, so
a member's comment or edit that mentioned anyone was refused. `mention_comment_member`
resolves one mentioned member and, when the kernel's own reads say the member gets a notice,
delivers it, choosing among the eight delivery variants from the member's inbox and
subscription as it reads them in the same transaction. `record_comment_edit_mentions` is
the bookkeeping of an edit. Each runs author-scoped copies it owns; every mention command
already checks that the comment is the caller's (`mention_author_only`).

`post_issue_comment_steps_allowed` (and the same for the two mention actions) is the install
check: whoever may start the action passes every step's role check, on every branch.
`own_comment_write_author_scoped` says the bookkeeping is the author's: when it writes, the
comment it records was written by the caller. `own_mention_copies_author_scoped` says every
author-scoped mention copy keeps the author check. -/

open Memex Memex.KernelApp Memex.KernelAppStd

namespace LinearPreview.CommentAction

def base : App := groupedBoardIndexedV7

def recordOwn := "tracker_record_own_comment_write"
def startOwn := "tracker_subscribe_own_comment_start"
def resumeOwn := "tracker_subscribe_own_comment_resume"

/-- The pairs: each author-scoped command, and the owner command whose checks and effects
it keeps. -/
def copies : List (String × String) :=
  [(recordOwn, "tracker_record_comment_mention_write"),
   (startOwn, "tracker_subscribe_commenter_thread_start"),
   (resumeOwn, "tracker_subscribe_commenter_thread_resume")]

/-- `owner` under the name `own`, allowing every role; every check and effect unchanged. -/
def authorScoped (own owner : String) : List Command :=
  (base.commands.filter (·.name == owner)).map fun c => { c with name := own, roles := [] }

/-- A delivery variant: its step id, the owner command, its author-scoped copy, and when it
applies: the member's inbox exists, their subscription exists, it is kept as it is (already
active), or a new one copies the member's reason from the retained archive (`copied`). The
archive is outside the app, so the shell reads that reason and passes it; the copy accepts
only a reason the earlier tracker wrote (`inheritedReasonKnown`), never other text. -/
structure Variant where
  id : String
  owner : String
  own : String
  inbox : Bool
  subscription : Bool
  keep : Bool := false
  copied : Bool := false

def variants : List Variant := [
  { id := "existing_inbox_existing_subscription",
    owner := "tracker_deliver_mention_existing_inbox_existing_subscription",
    own := "tracker_deliver_own_mention_existing_inbox_existing_subscription",
    inbox := true, subscription := true },
  { id := "existing_inbox_new_subscription",
    owner := "tracker_deliver_mention_existing_inbox_new_subscription",
    own := "tracker_deliver_own_mention_existing_inbox_new_subscription",
    inbox := true, subscription := false },
  { id := "new_inbox_existing_subscription",
    owner := "tracker_deliver_mention_new_inbox_existing_subscription",
    own := "tracker_deliver_own_mention_new_inbox_existing_subscription",
    inbox := false, subscription := true },
  { id := "new_inbox_new_subscription",
    owner := "tracker_deliver_mention_new_inbox_new_subscription",
    own := "tracker_deliver_own_mention_new_inbox_new_subscription",
    inbox := false, subscription := false },
  { id := "existing_inbox_existing_subscription_keep",
    owner := "tracker_deliver_mention_existing_inbox_existing_subscription_keep",
    own := "tracker_deliver_own_mention_existing_inbox_existing_subscription_keep",
    inbox := true, subscription := true, keep := true },
  { id := "new_inbox_existing_subscription_keep",
    owner := "tracker_deliver_mention_new_inbox_existing_subscription_keep",
    own := "tracker_deliver_own_mention_new_inbox_existing_subscription_keep",
    inbox := false, subscription := true, keep := true },
  { id := "existing_inbox_new_subscription_copied",
    owner := "tracker_deliver_mention_existing_inbox_new_subscription_copied",
    own := "tracker_deliver_own_mention_existing_inbox_new_subscription_copied",
    inbox := true, subscription := false, copied := true },
  { id := "new_inbox_new_subscription_copied",
    owner := "tracker_deliver_mention_new_inbox_new_subscription_copied",
    own := "tracker_deliver_own_mention_new_inbox_new_subscription_copied",
    inbox := false, subscription := false, copied := true }]

/-- The subscription reasons the earlier tracker wrote, and so the only ones its retained
archive holds: an issue's creator, a commenter, an assignee, a mentioned member, or one who
subscribed by hand. -/
def inheritedReasons : List String := ["creator", "commenter", "assignee", "mentioned", "manual"]

/-- The formula: the reason equals one of `inheritedReasons`. -/
def knownReason : Expr :=
  inheritedReasons.foldr (fun r e => .or (.eq (f "input.inherited_reason") (str r)) e)
    (.lit (.bool false))

/-- The condition the check names, with its cases. -/
def knownReasonCondition : Condition :=
  { id := "inherited_reason_known",
    meaning := "The copied reason is one the earlier tracker wrote: creator, commenter, assignee, mentioned or manual.",
    holds := .expr knownReason,
    examples := [
      { env := [("input.inherited_reason", .str "assignee")], holds := true },
      { env := [("input.inherited_reason", .str "manual")], holds := true },
      { env := [("input.inherited_reason", .str "click here")], holds := false }] }

/-- **A known reason.** A copied subscription's reason is one of `inheritedReasons`. -/
def inheritedReasonKnown : Check :=
  { code := "inherited_reason_unknown", reason := "Copy a subscription reason the archive holds.",
    holds := knownReason }

def resolveOwn := "tracker_resolve_own_comment_mention"
def recordEditOwn := "tracker_record_own_comment_edit"

/-- The mention copies: resolving, and the edit's bookkeeping, keep every check and effect. -/
def mentionCopies : List (String × String) :=
  [(resolveOwn, "tracker_resolve_comment_mention"),
   (recordEditOwn, "tracker_record_comment_mention_write")]

/-- The kernel's next revision of the comment, as the action reads it (`.nextRevision "c"`). -/
def nextRevisionParam : Param := { name := "next_comment_revision", kind := .int }

/-- **The saved revision.** `comment_revision` is the comment's displayed revision now: its
imported `legacy_revision` plus its kernel revision, less one (the shell's
`displayed_revision`), where the kernel revision is one below the next revision the action
read. A caller cannot name another revision of their comment, each a fresh mention key. -/
def currentRevision : Check :=
  { code := "mention_revision_current", reason := "Use the comment's current revision.",
    holds := .eq (.add (f "input.comment_revision") (.lit (.int 2)))
      (.add (f "c.legacy_revision") (f "input.next_comment_revision")) }

/-- A mention copy that pins `comment_revision` to the comment's current revision. -/
def pinRevision (c : Command) : Command :=
  { c with params := c.params ++ [nextRevisionParam], checks := c.checks ++ [currentRevision] }

/-- The notice a member's delivery writes: its comment and parent come from the comment the
command bound (`c`), and `details` is fixed text; no input text reaches another member's
Inbox. -/
def ownNotice : List (String × Expr) → List (String × Expr)
  | fields => (fields.filter (·.1 != "details")) ++
      [("details", .lit (.str "{\"mentioned\":true}")),
       ("comment", f "c.id"), ("parent", f "c.parent_id")]

/-- A delivery copy: every check of the owner command, and its effects except creating the
mention, which the action's `resolve` step (the resolve command's copy) creates first. The
two steps together write what the owner delivery command writes. -/
def keepEffect : KernelApp.Effect → Bool
  | .create "mention" _ _ => false
  | _ => true

def ownEffect : KernelApp.Effect → KernelApp.Effect
  | .create "notice" t fields => .create "notice" t (ownNotice fields)
  | e => e

def notDetails (p : Param) : Bool := p.name != "details"

def deliverOwn (own : String) (c : Command) : Command :=
  let copied := c.params.any (·.name == "inherited_reason")
  pinRevision
    { c with
      name := own
      roles := []
      params := c.params.filter notDetails
      checks := c.checks ++ (if copied then [inheritedReasonKnown] else [])
      effects := (c.effects.filter keepEffect).map ownEffect }

def deliverCopy (v : Variant) : List Command :=
  (base.commands.filter (·.name == v.owner)).map (deliverOwn v.own)

def ownCommands : List Command :=
  copies.flatMap (fun (own, owner) => authorScoped own owner) ++
  (authorScoped resolveOwn "tracker_resolve_comment_mention").map pinRevision ++
  authorScoped recordEditOwn "tracker_record_comment_mention_write" ++
  variants.flatMap deliverCopy

/-- The Inbox notice also names its comment and parent comment, which a member's delivery
writes from the comment it bound; the owner path's notices leave them unset. -/
def entryFields : List Field :=
  [{ id := "comment", kind := .uuid }, { id := "parent", kind := .uuid }]

def types : List RecordType :=
  base.types.map fun t =>
    if t.id == "tracker_inbox_entry" then { t with fields := t.fields ++ entryFields } else t

/-- The input `name` of `command`, as `command` declares it, made optional or not. -/
def inputOf (command name : String) (required : Bool := true) : List Param :=
  ((base.command? command).map fun c =>
    (c.params.filter (·.name == name)).map fun p => { p with required := required }).getD []

def issue : Expr := .eq (f "i.kind") (str "issue")
def subscribed : Expr := .isSet (f "s.id")

def postIssueComment : DeclaredAction where
  name := "post_issue_comment"
  params := inputOf "tracker_add_comment" "item" ++ inputOf "tracker_add_comment" "body" ++
    inputOf "tracker_add_comment" "parent" false ++
    inputOf "tracker_record_comment_mention_write" "request" false ++
    inputOf "tracker_subscribe_commenter_thread_start" "subscriber_reason" false
  reads := [
    { alias := "i", type := "tracker_item", source := .id (f "input.item") },
    { alias := "s", type := "tracker_issue_subscription",
      source := .unique [("item", f "input.item"), ("subscriber", f "actor")] }]
  steps := [
    { id := "add", command := "tracker_add_comment",
      args := [("item", .expr (f "input.item")), ("body", .expr (f "input.body")),
        ("parent", .expr (f "input.parent"))] },
    { id := "record", command := recordOwn,
      args := [("comment", .created "add" "c"), ("request", .expr (f "input.request"))],
      when := some (.isSet (f "input.request")) },
    { id := "resume", command := resumeOwn,
      args := [("authored", .created "add" "c"), ("subscription", .expr (f "s.id")),
        ("subscription_revision", .nextRevision "s")],
      when := some (.and issue (.and subscribed (.eq (f "s.subscribed") (.lit (.bool false))))) },
    { id := "start", command := startOwn,
      args := [("authored", .created "add" "c"),
        ("subscriber_reason", .expr (.ite (.isSet (f "input.subscriber_reason"))
          (f "input.subscriber_reason") (str "commenter")))],
      when := some (.and issue (.not subscribed)) }]
  owns := [recordOwn, startOwn, resumeOwn]

/-- The comment's member, inbox and subscription, read as the caller. -/
def mentionReads : List ActionRead := [
  { alias := "c", type := "tracker_comment", source := .id (f "input.comment") },
  { alias := "i", type := "tracker_item", source := .id (f "c.item") },
  { alias := "m", type := "tracker_member", source := .id (f "input.member") },
  { alias := "b", type := "tracker_inbox", source := .unique [("recipient", f "m.user_id")] },
  { alias := "s", type := "tracker_issue_subscription",
    source := .unique [("item", f "c.item"),
      ("subscriber", .ite (.isSet (f "b.id")) (f "b.operator") (f "m.user_id"))] }]

/-- The member gets a notice: the caller asks for it (a new mention), the comment is on an
issue, the member is not the caller and the member's inbox is not operated by the caller. -/
def delivers : Expr :=
  .and (.eq (f "input.deliver") (.lit (.bool true)))
    (.and (.eq (f "i.kind") (str "issue"))
      (.and (.not (.eq (f "m.user_id") (f "actor")))
        (.not (.and (.isSet (f "b.id")) (.eq (f "b.operator") (f "actor"))))))

/-- Which delivery variant runs, from what the action read. -/
def variantWhen (v : Variant) : Expr :=
  let inbox := .isSet (f "b.id")
  let sub := .isSet (f "s.id")
  let active := .eq (f "s.subscribed") (.lit (.bool true))
  let copied := .isSet (f "input.inherited_reason")
  let inboxIs := if v.inbox then inbox else .not inbox
  let subIs :=
    if v.subscription then .and sub (if v.keep then active else .not active)
    else .and (.not sub) (if v.copied then copied else .not copied)
  .and delivers (.and inboxIs subIs)

/-- Each delivery step gives the inputs its command declares. -/
def deliverArgs (v : Variant) : List (String × ActionArg) :=
  [("comment", .expr (f "c.id")), ("member", .expr (f "m.id")),
   ("comment_revision", .expr (f "input.comment_revision")),
   ("next_comment_revision", .nextRevision "c"), ("entry", .expr (f "input.entry"))] ++
  (if v.inbox then [("inbox", .expr (f "b.id"))] else []) ++
  (if v.subscription then
    [("subscription", .expr (f "s.id"))] ++
      (if v.keep then [] else [("subscription_revision", .nextRevision "s")])
   else []) ++
  (if v.copied then [("inherited_reason", .expr (f "input.inherited_reason"))] else [])

def mentionCommentMember : DeclaredAction where
  name := "mention_comment_member"
  params := inputOf "tracker_resolve_comment_mention" "comment" ++
    inputOf "tracker_resolve_comment_mention" "member" ++
    inputOf "tracker_resolve_comment_mention" "comment_revision" ++
    [{ name := "deliver", kind := .bool }] ++
    inputOf "tracker_deliver_mention_new_inbox_new_subscription" "entry" false ++
    inputOf "tracker_deliver_mention_new_inbox_new_subscription_copied" "inherited_reason" false
  reads := mentionReads
  steps :=
    { id := "resolve", command := resolveOwn,
      args := [("comment", .expr (f "c.id")), ("member", .expr (f "m.id")),
        ("comment_revision", .expr (f "input.comment_revision")),
        ("next_comment_revision", .nextRevision "c")] } ::
    variants.map fun v =>
      { id := v.id, command := v.own, args := deliverArgs v, when := some (variantWhen v) }
  owns := resolveOwn :: variants.map (·.own)

def recordCommentEditMentions : DeclaredAction where
  name := "record_comment_edit_mentions"
  params := inputOf "tracker_record_comment_mention_write" "comment" ++
    inputOf "tracker_record_comment_mention_write" "request"
  steps := [
    { id := "record", command := recordEditOwn,
      args := [("comment", .expr (f "input.comment")), ("request", .expr (f "input.request"))] }]
  owns := [recordEditOwn]

/-- Each copy's purpose and input labels are its owner command's. -/
def copiedNotes : List Note :=
  (copies ++ mentionCopies ++
    variants.map fun v => (v.own, v.owner)).flatMap fun (own, owner) => base.rationale.notes.filterMap fun n =>
    match n.subject with
    | .command c => if c == owner then some { n with subject := .command own } else none
    | .input c p => if c == owner && p != "details" then some { n with subject := .input own p }
        else none
    | _ => none

def actionNotes : List Note := [
  { subject := .command "post_issue_comment",
    purpose := "Post a comment and keep its author subscribed to the issue in one step." },
  { subject := .input "post_issue_comment" "item", label := "Discussion item" },
  { subject := .input "post_issue_comment" "body", label := "Comment text" },
  { subject := .input "post_issue_comment" "parent", label := "Parent comment" },
  { subject := .input "post_issue_comment" "request", label := "Exact mention resolution plan" },
  { subject := .input "post_issue_comment" "subscriber_reason",
    label := "Commenter or copied active subscription reason" },
  { subject := .command "mention_comment_member",
    purpose := "Resolve one member mentioned in your comment and notify them when they are newly mentioned." },
  { subject := .input "mention_comment_member" "comment", label := "Your comment" },
  { subject := .input "mention_comment_member" "member", label := "Mentioned member" },
  { subject := .input "mention_comment_member" "comment_revision", label := "Comment revision",
    unit := some "revision" },
  { subject := .input "mention_comment_member" "deliver", label := "Newly mentioned" },
  { subject := .input "mention_comment_member" "entry", label := "Inbox notice id" },
  { subject := .input "mention_comment_member" "inherited_reason",
    label := "Subscription reason copied from the archive" },
  { subject := .command "record_comment_edit_mentions",
    purpose := "Record the mention plan of an edit to your own comment." },
  { subject := .input "record_comment_edit_mentions" "comment", label := "Your comment" },
  { subject := .input "record_comment_edit_mentions" "request",
    label := "Exact mention resolution plan" }]

/-- The pinned revision each mention copy takes, and the notice's comment fields. -/
def revisionNotes : List Note :=
  (resolveOwn :: variants.map (·.own)).map (fun n =>
    { subject := .input n "next_comment_revision", label := "Next comment revision",
      unit := some "revision" }) ++
  [{ subject := .field "tracker_inbox_entry" "comment", label := "Comment" },
   { subject := .field "tracker_inbox_entry" "parent", label := "Parent comment" }]

/-- The tracker member also starts the action. -/
def actors : List Actor :=
  base.rationale.actors.map fun a =>
    if a.id == "tracker_member" then { a with calls := a.calls ++
      ["post_issue_comment", "mention_comment_member", "record_comment_edit_mentions"] } else a

end LinearPreview.CommentAction

namespace LinearPreview

open CommentAction in
def commentActionV8 : App :=
  { base with
    version := groupedBoardIndexedV7.version + 1
    types := types
    commands := base.commands ++ ownCommands
    actions := [postIssueComment, mentionCommentMember, recordCommentEditMentions]
    rationale := { base.rationale with
      conditions := base.rationale.conditions ++ [knownReasonCondition]
      notes := base.rationale.notes ++ copiedNotes ++ actionNotes ++ revisionNotes
      actors := actors } }

def mCommentAction : Migration := {}

open CommentAction in
/-- **A member passes every step.** Whoever may start `post_issue_comment` (every role)
passes the role check of each of its steps, on every branch. -/
theorem post_issue_comment_steps_allowed (held : List String)
    (start : rolesAllow held postIssueComment.roles = true) {s : ActionStep}
    (hs : s ∈ postIssueComment.steps) {c : Command}
    (hc : commentActionV8.command? s.command = some c) : rolesAllow held c.roles = true :=
  DeclaredAction.steps_allowed (app := commentActionV8) (by decide +kernel)
    (by simp [commentActionV8]) start hs hc

open CommentAction in
/-- **A member passes every mention step**, on every branch. -/
theorem mention_comment_member_steps_allowed (held : List String)
    (start : rolesAllow held mentionCommentMember.roles = true) {s : ActionStep}
    (hs : s ∈ mentionCommentMember.steps) {c : Command}
    (hc : commentActionV8.command? s.command = some c) : rolesAllow held c.roles = true :=
  DeclaredAction.steps_allowed (app := commentActionV8) (by decide +kernel)
    (by simp [commentActionV8]) start hs hc

open CommentAction in
/-- **A member passes the edit's bookkeeping step.** -/
theorem record_comment_edit_mentions_steps_allowed (held : List String)
    (start : rolesAllow held recordCommentEditMentions.roles = true) {s : ActionStep}
    (hs : s ∈ recordCommentEditMentions.steps) {c : Command}
    (hc : commentActionV8.command? s.command = some c) : rolesAllow held c.roles = true :=
  DeclaredAction.steps_allowed (app := commentActionV8) (by decide +kernel)
    (by simp [commentActionV8]) start hs hc

/-- The author check, as `tracker_record_comment_mention_write` declares it. -/
def authorOnly : Expr := .eq (.field "c.author_id") (.field "actor")

open CommentAction in
/-- The author-scoped bookkeeping command keeps the author check. -/
theorem own_comment_write_checks_author :
    (commentActionV8.command? recordOwn).all (·.checks.any (·.holds == authorOnly)) = true := by
  decide +kernel

open CommentAction in
/-- **The bookkeeping is the author's.** When the author-scoped bookkeeping command writes,
the comment it records (bound as `c`) was written by the caller. -/
theorem own_comment_write_author_scoped {c : Command}
    (hc : commentActionV8.command? recordOwn = some c) {store : Store} {inputs : Record}
    {actor : String} {now : Int} {ids : List String} {writes : List Write}
    (ran : c.run store inputs actor now ids = .writes writes) :
    ∃ env, bindAll store c.bindings (initialEnv store inputs actor now) = some env ∧
      (authorOnly.eval env).truthy = true := by
  have has := own_comment_write_checks_author
  rw [hc] at has
  simp only [Option.all_some, List.any_eq_true, beq_iff_eq] at has
  obtain ⟨k, mem, holds⟩ := has
  obtain ⟨env, bound, all⟩ := run_writes_only_if_checks_hold c store inputs actor now ids writes ran
  exact ⟨env, bound, holds ▸ all k mem⟩

open CommentAction in
/-- **Every mention copy is the author's.** Each author-scoped mention command the actions
own keeps `mention_author_only`: it writes only for a comment the caller wrote. -/
theorem own_mention_copies_author_scoped :
    (resolveOwn :: recordEditOwn :: variants.map (·.own)).all (fun n =>
      (commentActionV8.command? n).all (·.checks.any (·.holds == authorOnly))) = true := by
  decide +kernel

open CommentAction in
/-- **No caller text reaches another member.** Every member delivery copy takes no `details`;
one that takes `inherited_reason` accepts only a reason of `inheritedReasons`
(`inherited_reason_unknown`); and it and the resolve copy refuse any revision but the
comment's current one (`mention_revision_current`). -/
theorem own_mentions_pin_revision_and_take_no_text :
    (resolveOwn :: variants.map (·.own)).all (fun n =>
      (commentActionV8.command? n).all fun c =>
        c.params.all (·.name != "details") &&
        (!c.params.any (·.name == "inherited_reason") ||
          c.checks.any (·.code == "inherited_reason_unknown")) &&
        c.checks.any (·.code == "mention_revision_current")) = true := by
  decide +kernel

end LinearPreview
