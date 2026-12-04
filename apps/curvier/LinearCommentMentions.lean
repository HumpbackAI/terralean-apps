import LinearCommentAction
import Memex.KernelAppAuth

/-! Post and edit comments and resolve their Markdown mentions in one transaction.
The caller supplies comment text. The kernel derives the audience, the saved revision,
and the Inbox entry identity. A sealed archive supplies inherited subscriptions and the
members seen by retained versions before this recipe was installed. -/

open Memex Memex.KernelApp Memex.KernelAppStd

namespace LinearPreview.CommentMentions

def base := commentActionV8
def inheritedType := "tracker_inherited_subscription"
def seenType := "tracker_comment_mention_seen"
def readyType := "tracker_comment_archive_ready"
def seedSubscription := "tracker_seed_inherited_subscription"
def seedSeen := "tracker_seed_comment_mention_seen"
def sealArchive := "tracker_seal_comment_archive"

def inheritedSubscription : RecordType where
  id := inheritedType
  fields := [ref "item" "tracker_item", fld "user_id" .uuid true, fld "reason" .str true]
  uniques := [["item", "user_id"]]
  queryable := ["item", "user_id"]
  appendOnly := true

def seenMention : RecordType where
  id := seenType
  fields := [ref "comment" "tracker_comment", fld "user_id" .uuid true]
  uniques := [["comment", "user_id"]]
  queryable := ["comment", "user_id"]
  appendOnly := true

def archiveReady : RecordType where
  id := readyType
  fields := [ref "root" "tracker_root", fld "manifest_sha256" .str true,
    fld "subscriptions" .int true, fld "seen" .int true, fld "sealed" .bool true]
  uniques := [["root"]]
  queryable := ["root"]
  appendOnly := true

def integer (value : Int) : Expr := .lit (.int value)
def yes : Expr := .lit (.bool true)
def no : Expr := .lit (.bool false)

def rootParam := refParam "root" "tracker_root"

def readyBinding : Binding :=
  { alias := "ready", type := readyType, source := .unique [("root", "root")], optional := true }

def archiveSeedChecks : List Check := [
  { code := "comment_archive_wrong_root"
    reason := "Seed the archive for the workspace of this item."
    holds := .eq (f "input.root") (f "i.root") },
  { code := "comment_archive_already_sealed"
    reason := "Seed retained rows before sealing the workspace comment archive."
    holds := .not (.isSet (f "ready.id")) }]

def knownSeedReason : Expr :=
  CommentAction.inheritedReasons.foldr
    (fun reason known => .or (.eq (f "input.reason") (str reason)) known) no

def manifestRequired : Expr :=
  .and (.not (.eq (f "input.manifest_sha256") (str "")))
    (.and (.not (.lt (f "input.subscriptions") (integer 0)))
      (.not (.lt (f "input.seen") (integer 0))))

def seedInheritedSubscription : Command where
  name := seedSubscription
  roles := ["owner"]
  params := [rootParam, refParam "item" "tracker_item", param "user_id" .uuid, param "reason" .str]
  bindings := [bindInput "i" "tracker_item" "item", readyBinding]
  checks := archiveSeedChecks ++ [{
    code := "inherited_reason_unknown"
    reason := "Use a subscription reason recorded by the retained tracker."
    holds := knownSeedReason }]
  effects := [.create "subscription" inheritedType
    [("item", f "input.item"), ("user_id", f "input.user_id"), ("reason", f "input.reason")]]

def seedMentionSeen : Command where
  name := seedSeen
  roles := ["owner"]
  params := [rootParam, refParam "comment" "tracker_comment", param "user_id" .uuid]
  bindings := [bindInput "c" "tracker_comment" "comment",
    bindField "i" "tracker_item" "c" "item", readyBinding]
  checks := archiveSeedChecks
  effects := [.create "seen" seenType [("comment", f "input.comment"), ("user_id", f "input.user_id")]]

def sealCommentArchive : Command where
  name := sealArchive
  roles := ["owner"]
  params := [rootParam, param "manifest_sha256" .str,
    param "subscriptions" .int, param "seen" .int]
  checks := [{
    code := "comment_archive_manifest_required"
    reason := "Supply the checked archive manifest and its nonnegative row counts."
    holds := manifestRequired }]
  effects := [.create "ready" readyType [("sealed", yes), ("root", f "input.root"),
    ("manifest_sha256", f "input.manifest_sha256"), ("subscriptions", f "input.subscriptions"),
    ("seen", f "input.seen")]]

def archiveCommands := [seedInheritedSubscription, seedMentionSeen, sealCommentArchive]

def addOwn := "tracker_post_comment_with_mentions"
def editOwn := "tracker_edit_comment_with_mentions"
def kernelRevisionParam := param "kernel_revision" .int
def expectedRevisionParam := param "expected_revision" .int

def archiveCheck : Check :=
  { code := "comment_archive_not_ready"
    reason := "Wait for the workspace comment archive to be imported and sealed."
    holds := .and (.eq (f "input.root") (f "i.root")) (.eq (f "ready.sealed") yes) }

def editRevisionCheck : Check :=
  { code := "comment_revision_conflict"
    reason := "Reload the comment and edit its latest revision."
    holds := .eq (.add (f "input.expected_revision") (integer 2))
      (.add (f "c.legacy_revision") (f "input.kernel_revision")) }

def saveCopy (editing : Bool) (c : Command) : Command :=
  { c with
    name := if editing then editOwn else addOwn
    params := c.params ++ [rootParam] ++
      (if editing then [expectedRevisionParam, kernelRevisionParam] else [])
    bindings := c.bindings ++ [readyBinding]
    checks := c.checks ++ [archiveCheck] ++ (if editing then [editRevisionCheck] else []) }

def saveCommands : List Command :=
  [saveCopy false Curvier.Labels.trackerAddComment,
    saveCopy true Curvier.Labels.trackerEditComment]

def savedRevision : Expr :=
  .sub (.add (f "c.legacy_revision") (f "input.kernel_revision")) (integer 1)

def positiveSavedRevision : Expr := .lt (integer 0) savedRevision

def recipientMatches : Check :=
  { code := "mention_user_mismatch", reason := "Use the user id of the bound mentioned member.",
    holds := .eq (f "input.user_id") (f "m.user_id") }

def noticeFields (fields : List (String × Expr)) : List (String × Expr) :=
  CommentAction.ownNotice (fields.filter (·.1 != "entry")) ++ [("entry", f "delivery.id")]

def mentionEffect : KernelApp.Effect → KernelApp.Effect
  | .create "notice" t fields => .create "notice" t (noticeFields fields)
  | .create "mention" t fields => .create "mention" t
      (fields.map fun (name, expression) =>
        (name, if name == "comment_revision" then savedRevision else expression))
  | effect => effect

def mentionName (editing : Bool) (variant : String) : String :=
  (if editing then "tracker_edit_comment_" else "tracker_post_comment_") ++ variant

/-- The lookup's two cases cannot share a created alias. Only direct field reads
in these effects refer to earlier creates (the new Inbox and delivery). -/
def missingEffects (effects : List KernelApp.Effect) : List KernelApp.Effect :=
  let aliases := createdAliases effects
  let rewrite : Expr → Expr
    | .field name =>
      if name == "delivery.id" then f "delivery_first.id"
      else if aliases.contains "b" && name == "b.id" then f "b_first.id"
      else if aliases.contains "b" && name == "b.operator" then f "b_first.operator"
      else f name
    | e => e
  let fields := List.map (fun (name, expr) => (name, rewrite expr))
  effects.map fun
    | .create alias type values => .create (alias ++ "_first") type (fields values)
    | .update alias values => .update alias (fields values)
    | effect => effect

def copiedMention (name : String) (c : Command) : Command :=
  let effects := c.effects.map mentionEffect
  let copied := c.params.any (·.name == "inherited_reason")
  { c with
    name := name
    roles := []
    params := c.params.filter (fun p => !(["details", "entry", "comment_revision"].contains p.name)) ++
      [kernelRevisionParam, param "user_id" .uuid]
    bindings :=
      { alias := "prior", type := seenType,
        source := .unique [("comment", "comment"), ("user_id", "user_id")], optional := true } ::
        c.bindings
    checks := (c.checks.map fun k => if k.code == "mention_revision_invalid" then
      { k with holds := positiveSavedRevision } else k) ++ [recipientMatches] ++
      (if copied then [CommentAction.inheritedReasonKnown] else [])
    effects := effects
    orCreate := some { alias := "first_seen", fields := [], effects := missingEffects effects } }

def mentionSources : List (String × String) :=
  ("resolve", "tracker_resolve_comment_mention") ::
    CommentAction.variants.map (fun v => (v.id, v.owner))

/-- The commands named in `mentionSources`, in the same order. -/
def mentionSourceCommands : List Command := [
  Curvier.Conversion.trackerResolveCommentMention,
  Curvier.Conversion.trackerDeliverMentionExistingInboxExistingSubscription,
  Curvier.Conversion.trackerDeliverMentionExistingInboxNewSubscription,
  Curvier.Conversion.trackerDeliverMentionNewInboxExistingSubscription,
  Curvier.Conversion.trackerDeliverMentionNewInboxNewSubscription,
  Curvier.Activity.trackerDeliverMentionExistingInboxExistingSubscriptionKeep,
  Curvier.Activity.trackerDeliverMentionNewInboxExistingSubscriptionKeep,
  Curvier.Activity.trackerDeliverMentionExistingInboxNewSubscriptionCopied,
  Curvier.Activity.trackerDeliverMentionNewInboxNewSubscriptionCopied]

def mentionCommands (editing : Bool) : List Command :=
  (mentionSources.zip mentionSourceCommands).map fun ((variant, _), c) =>
    copiedMention (mentionName editing variant) c

def byId (alias type : String) (value : Expr) : ActionRead :=
  { alias := alias, type := type, source := .id value }

def byKey (alias type : String) (key : List (String × Expr)) : ActionRead :=
  { alias := alias, type := type, source := .unique key }

def isIssue : Expr := .eq (f "i.kind") (str "issue")
def readPresent (alias : String) : Expr := .isSet (f (alias ++ ".id"))

def eligible (editing : Bool) : Expr :=
  .and (readPresent "m")
    (.and isIssue (.and (.not (.eq (f "m.user_id") (f "actor")))
      (.and (.not (.eq (f "b.operator") (f "actor")))
        (if editing then .not (readPresent "seen") else yes))))

def variantWhen (editing : Bool) (v : CommentAction.Variant) : Expr :=
  let inbox := readPresent "b"
  let subscribed := readPresent "s"
  let active := .eq (f "s.subscribed") yes
  let copied := readPresent "inherited"
  let inboxIs := if v.inbox then inbox else .not inbox
  let subIs := if v.subscription then
    .and subscribed (if v.keep then active else .not active)
  else
    .and (.not subscribed) (if v.copied then copied else .not copied)
  .and (eligible editing) (.and inboxIs subIs)

def commentArg (editing : Bool) : ActionArg :=
  if editing then .expr (f "c.id") else .created "add" "c"

def mentionArgs (editing : Bool) : List (String × ActionArg) :=
  [("comment", commentArg editing), ("member", .expr (f "m.id")),
   ("user_id", .expr (f "recipient_id")), ("kernel_revision",
    if editing then .nextRevision "c" else .expr (integer 1))]

def variantArgs (editing : Bool) (v : CommentAction.Variant) : List (String × ActionArg) :=
  mentionArgs editing ++ (if v.inbox then [("inbox", .expr (f "b.id"))] else []) ++
    (if v.subscription then [("subscription", .expr (f "s.id"))] ++
      (if v.keep then [] else [("subscription_revision", .nextRevision "s")]) else []) ++
    (if v.copied then [("inherited_reason", .expr (f "inherited.reason"))] else [])

def mentionsLoop (editing : Bool) : ActionForEach where
  id := "mentions"
  source := .markdownMentions (f "input.body")
  item := "recipient_id"
  cap := 50
  reads := [
    byKey "m" "tracker_member" [("root", f "i.root"), ("user_id", f "recipient_id")],
    byKey "b" "tracker_inbox" [("recipient", f "m.user_id")],
    byKey "s" "tracker_issue_subscription" [("item", f "i.id"),
      ("subscriber", .ite (readPresent "b") (f "b.operator") (f "m.user_id"))],
    byKey "inherited" inheritedType [("item", f "i.id"), ("user_id", f "m.user_id")]] ++
    (if editing then [byKey "seen" seenType [("comment", f "c.id"), ("user_id", f "m.user_id")]]
      else [])
  steps := {
      id := "resolve"
      command := mentionName editing "resolve"
      args := mentionArgs editing
      when := some (.and (readPresent "m") (.not (eligible editing))) } ::
    CommentAction.variants.map fun v =>
      { id := v.id, command := mentionName editing v.id, args := variantArgs editing v,
        when := some (variantWhen editing v) }

def mentionOwns (editing : Bool) := mentionSources.map fun (name, _) => mentionName editing name

def postIssueComment : DeclaredAction where
  name := "post_issue_comment"
  params := [refParam "item" "tracker_item", param "body" .markdown,
    refParam "parent" "tracker_comment" false]
  reads := [
    byId "i" "tracker_item" (f "input.item"),
    byKey "author_sub" "tracker_issue_subscription" [("item", f "input.item"), ("subscriber", f "actor")],
    byKey "author_inherited" inheritedType [("item", f "input.item"), ("user_id", f "actor")]]
  steps := [
    { id := "add", command := addOwn, args := [
      ("item", .expr (f "input.item")), ("body", .expr (f "input.body")),
      ("parent", .expr (f "input.parent")), ("root", .expr (f "i.root"))] },
    { id := "resume", command := CommentAction.resumeOwn, args := [
      ("authored", .created "add" "c"), ("subscription", .expr (f "author_sub.id")),
      ("subscription_revision", .nextRevision "author_sub")],
      when := some (.and isIssue (.and (readPresent "author_sub")
        (.eq (f "author_sub.subscribed") no))) },
    { id := "start", command := CommentAction.startOwn, args := [
      ("authored", .created "add" "c"), ("subscriber_reason",
        .expr (.ite (readPresent "author_inherited") (f "author_inherited.reason") (str "commenter")))],
      when := some (.and isIssue (.not (readPresent "author_sub"))) }]
  owns := [addOwn, CommentAction.resumeOwn, CommentAction.startOwn] ++ mentionOwns false
  forEach := some (mentionsLoop false)

def editIssueComment : DeclaredAction where
  name := "edit_issue_comment"
  params := [refParam "comment" "tracker_comment", param "body" .markdown, expectedRevisionParam]
  reads := [byId "c" "tracker_comment" (f "input.comment"), byId "i" "tracker_item" (f "c.item")]
  steps := [{ id := "edit", command := editOwn, args := [
    ("comment", .expr (f "input.comment")), ("body", .expr (f "input.body")),
    ("root", .expr (f "i.root")), ("expected_revision", .expr (f "input.expected_revision")),
    ("kernel_revision", .nextRevision "c")] }]
  owns := editOwn :: mentionOwns true
  forEach := some (mentionsLoop true)

def retired : List String :=
  [CommentAction.recordOwn, CommentAction.resolveOwn, CommentAction.recordEditOwn,
    "mention_comment_member", "record_comment_edit_mentions",
    "tracker_add_comment", "tracker_edit_comment", "tracker_resolve_comment_mention",
    "tracker_record_comment_mention_write"] ++
  CommentAction.variants.flatMap (fun variant => [variant.own, variant.owner])

def retainedNote (n : Note) : Bool :=
  match n.subject with
  | .command name => !retired.contains name && name != postIssueComment.name
  | .input name _ => !retired.contains name && name != postIssueComment.name
  | _ => true

/-- Keep and drop contiguous sections of the pinned version-eight inventory.
Using positions keeps export reduction within the checker's budget. -/
def retainSections {α : Type} (values : List α) : List (Nat × Nat) → List α
  | [] => values
  | (kept, retired) :: rest =>
    values.take kept ++ retainSections (values.drop (kept + retired)) rest

def commandSections : List (Nat × Nat) := [(8, 2), (171, 2), (1, 8)]
def noteSections : List (Nat × Nat) :=
  [(214, 5), (25, 2), (1391, 7), (9, 30), (1, 30)]
def callSections : List (Nat × Nat) := [(3, 2), (161, 2), (1, 8)]

def authorCopies : List Command :=
  [(CommentAction.startOwn, Curvier.Activity.trackerSubscribeCommenterThreadStart),
    (CommentAction.resumeOwn, Curvier.Activity.trackerSubscribeCommenterThreadResume)].map
    fun (name, c) => { c with name := name, roles := [] }

def retainedCommands : List Command :=
  retainSections CommentAction.base.commands commandSections ++ authorCopies

def retainedNotes : List Note :=
  let previous := CommentAction.base.rationale.notes
  let subscriptions := [(CommentAction.startOwn, 1798, 3), (CommentAction.resumeOwn, 1794, 4)]
  let copied := subscriptions.flatMap fun (name, slot, count) =>
    ((previous.drop slot).take count).map fun n =>
      match n.subject with
      | .command _ => { n with subject := .command name }
      | .input _ input => { n with subject := .input name input }
      | _ => n
  retainSections previous noteSections ++ copied ++
    [{ subject := .field "tracker_inbox_entry" "comment", label := "Comment" },
     { subject := .field "tracker_inbox_entry" "parent", label := "Parent comment" }]

def addedCommands := archiveCommands ++ saveCommands ++ mentionCommands false ++ mentionCommands true

def commandNote (name purpose : String) : Note := { subject := .command name, purpose := purpose }
def inputNote (name input label : String) : Note := { subject := .input name input, label := label }

def label (name : String) := if name == "manifest_sha256" then "Manifest digest" else name

def units (name : String) : Option String :=
  if name == "subscriptions" || name == "seen" then some "rows" else some "revisions"

def parameterNote (command : String) (p : Param) : Note :=
  { inputNote command p.name (label p.name) with
    unit := if p.kind == .int then units p.name else none }

def conditions : List Condition := [
  { id := "comment_archive_inherited_reason"
    meaning := "The subscription reason was written by the retained tracker."
    holds := .expr knownSeedReason
    examples := [
      { env := [("input.reason", .str "assignee")], holds := true },
      { env := [("input.reason", .str "other")], holds := false }] },
  { id := "comment_archive_manifest_supplied"
    meaning := "The archive manifest has a digest and nonnegative inventory totals."
    holds := .expr manifestRequired
    examples := [
      { env := [("input.manifest_sha256", .str "digest"), ("input.subscriptions", .int 2),
          ("input.seen", .int 0)], holds := true },
      { env := [("input.manifest_sha256", .str "digest"), ("input.subscriptions", .int 2),
          ("input.seen", .int (-1))], holds := false }] },
  { id := "comment_archive_ready_for_item"
    meaning := "The item's workspace archive was sealed before the comment write."
    holds := .expr archiveCheck.holds
    examples := [
      { env := [("input.root", .str "workspace"), ("i.root", .str "workspace"),
          ("ready.sealed", .bool true)], holds := true },
      { env := [("input.root", .str "workspace"), ("i.root", .str "workspace")], holds := false }] },
  { id := "comment_saved_revision_positive"
    meaning := "The displayed revision exists and is positive."
    holds := .expr positiveSavedRevision
    examples := [
      { env := [("c.legacy_revision", .int 2), ("input.kernel_revision", .int 1)],
        holds := true },
      { env := [("c.legacy_revision", .int 0), ("input.kernel_revision", .int 1)],
        holds := false }] }]

def commentRevisionQuantity : Quantity where
  id := "saved_comment_displayed_revision"
  meaning := "The imported displayed revision plus the saved kernel revision less one."
  unit := some "revisions"
  value := .expr savedRevision
  examples := [{
    env := [("c.legacy_revision", .int 6), ("input.kernel_revision", .int 3)]
    value := .int 8 }]

def notes : List Note :=
  [commandNote postIssueComment.name "Post a comment and deliver its eligible issue mentions.",
   commandNote editIssueComment.name "Revise your comment and deliver its first eligible mentions.",
   commandNote seedSubscription "Import a retained member's subscription reason.",
   commandNote seedSeen "Import a member already seen in a retained comment revision.",
   commandNote sealArchive "Seal the checked comment archive for live writes.",
   commandNote addOwn "Save a comment after confirming the comment archive is ready.",
   commandNote editOwn "Save your latest comment revision after confirming the archive is ready."] ++
  (mentionOwns false ++ mentionOwns true).map (fun n =>
    commandNote n "Resolve a recipient from the comment and deliver the notice when eligible.") ++
  ([postIssueComment, editIssueComment].flatMap fun a =>
    a.params.map (parameterNote a.name)) ++
  (addedCommands.flatMap fun c => c.params.map (parameterNote c.name)) ++
  ([inheritedSubscription, seenMention, archiveReady].flatMap fun t =>
    t.fields.map fun field => {
      subject := .field t.id field.id
      label := label field.id
      unit := if field.kind == .int then units field.id else none })

def sealPromise : Promise where
  id := "comment_archive_explicitly_sealed"
  sentence := "Every ready record marks the retained comment archive as explicitly sealed."
  record := readyType
  holds := .expr (.eq (f "sealed") yes)
  backing := .preserved "LinearPreview.CommentMentions.archive_explicitly_sealed"

end LinearPreview.CommentMentions

namespace LinearPreview

open CommentMentions in
def commentMentionsV9 : App :=
  { base with
    version := base.version + 1
    types := base.types ++ [inheritedSubscription, seenMention, archiveReady]
    commands := retainedCommands ++ addedCommands
    actions := [postIssueComment, editIssueComment]
    rationale := { base.rationale with
      notes := retainedNotes ++ notes
      conditions := base.rationale.conditions ++ conditions
      quantities := base.rationale.quantities ++ [commentRevisionQuantity]
      promises := base.rationale.promises ++ [sealPromise]
      actors := CommentAction.base.rationale.actors.map fun a =>
        if a.id == "tracker_member" then
          { a with calls := retainSections a.calls callSections ++ [postIssueComment.name, editIssueComment.name] }
        else a } }

def mCommentMentions : Migration := {}

namespace CommentMentions

def sealExpr : Expr := .eq (f "sealed") yes

private def preservesSeal : KernelApp.Effect → Bool
  | .create _ type fields =>
    type != readyType || fields.head? == some ("sealed", yes)
  | .update _ fields => !(fields.any (·.1 == "sealed"))
  | _ => true

private theorem get_sealed_filter (pred : String × Value → Bool)
    (keeps : ∀ v, pred ("sealed", v) = true) (fields : Record) :
    Record.get (fields.filter pred) "sealed" = fields.get "sealed" := by
  induction fields with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨key, value⟩ := entry
    by_cases same : key = "sealed"
    · subst key
      simp [Record.get, keeps]
    · by_cases keep : pred (key, value) = true <;> simp [keep, Record.get, same, ih]

private theorem get_sealed_append (assigned old : Record)
    (absent : ∀ e ∈ assigned, e.1 ≠ "sealed") :
    Record.get (assigned ++ old) "sealed" = old.get "sealed" := by
  induction assigned with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨key, value⟩ := entry
    simp [Record.get, absent (key, value) (by simp),
      ih (fun e h => absent e (List.mem_cons_of_mem _ h))]

private theorem preservesSeal_sound (now : Int) (effect : KernelApp.Effect)
    (valid : preservesSeal effect = true) :
    effect.PreservesFields readyType fun fields =>
      (sealExpr.eval (("now", .int now) :: fields)).truthy = true := by
  simp only [sealExpr, f, yes, Expr.eval, Record.get]
  cases effect with
  | create alias type fields =>
    intro target env
    subst type
    simp [preservesSeal] at valid
    cases fields with
    | nil => simp at valid
    | cons entry rest =>
      have same : entry = ("sealed", yes) := by simpa using valid
      subst entry
      simp [assign, yes, Expr.eval, Record.get, eqV, Value.truthy]
  | update alias fields =>
    intro env old prior
    have assignedAbsent : ∀ row ∈ assign env fields, row.1 ≠ "sealed" := by
      intro row member
      simp only [assign, List.mem_map] at member
      obtain ⟨⟨key, expr⟩, inside, rfl⟩ := member
      intro target
      change key = "sealed" at target
      subst key
      have found : fields.any (·.1 == "sealed") = true :=
        List.any_eq_true.mpr ⟨("sealed", expr), inside, by simp⟩
      simp [preservesSeal, found] at valid
    have unchanged : (overlay old (assign env fields)).get "sealed" = old.get "sealed" := by
      unfold overlay
      rw [get_sealed_append _ _ (fun row member => assignedAbsent row (List.mem_filter.mp member).1)]
      apply get_sealed_filter
      intro v
      simp only [Bool.not_eq_true', List.any_eq_false]
      intro row member equals
      exact assignedAbsent row member (beq_iff_eq.mp equals)
    rw [unchanged]
    exact prior
  | _ => trivial

private def sealSafe (command : Command) : Bool :=
  command.effects.all preservesSeal &&
    command.orCreate.all (fun m => m.effects.all preservesSeal &&
      (command.lookup?).all (fun (_, type, _) => type != readyType))

section Proofs

/-- The checked root marker is explicitly sealed. Neither case of a command which
looks up the first-seen key can create or weaken that marker. -/
theorem archive_explicitly_sealed : sealPromise.PreservedForEveryCaller commentMentionsV9 := by
  apply sealPromise.preserved_of_planned commentMentionsV9 sealExpr rfl
  intro now command member look inputs effect performed
  have safe : commentMentionsV9.commands.all sealSafe = true := by decide +kernel
  have perCommand := List.all_eq_true.mp safe command member
  apply preservesSeal_sound now effect
  simp only [sealSafe, Bool.and_eq_true] at perCommand
  unfold Command.planned at performed
  split at performed
  · rename_i m alias type parts caseDecl lookup
    rw [caseDecl, lookup] at perCommand
    simp only [Option.all_some, Bool.and_eq_true] at perCommand
    split at performed
    · exact List.all_eq_true.mp perCommand.1 effect performed
    · rcases List.mem_cons.mp performed with made | other
      · rw [made]
        simp [preservesSeal, perCommand.2.2]
      · exact List.all_eq_true.mp perCommand.2.1 effect other
  · exact List.all_eq_true.mp perCommand.1 effect performed

/-- Every caller who may start either action passes the roles of every fixed and loop step. -/
theorem comment_steps_allowed {action : DeclaredAction}
    (actionMember : action ∈ commentMentionsV9.actions) {held : List String}
    (start : rolesAllow held action.roles = true) {step : ActionStep}
    (stepMember : step ∈ action.allSteps) {command : Command}
    (named : commentMentionsV9.command? step.command = some command) :
    rolesAllow held command.roles = true :=
  DeclaredAction.allSteps_allowed (by decide +kernel) actionMember start stepMember named

/-- There is no unowned member command for selecting a recipient or choosing a revision. -/
theorem comment_mention_copies_keep_author_check :
    (mentionOwns false ++ mentionOwns true ++ [editOwn]).all (fun name =>
      commentMentionsV9.ownedCommand name &&
      (commentMentionsV9.command? name).any (fun command =>
        command.checks.any (·.holds == LinearPreview.authorOnly))) = true := by
  decide +kernel

end Proofs

end CommentMentions

end LinearPreview
