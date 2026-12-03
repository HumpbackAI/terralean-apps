import Tracker.Labels

/-!
# Reactions and project moves

Emoji reactions on comments, and moving an issue between projects and milestones.
-/

open Memex Memex.KernelApp Memex.KernelAppStd Memex.DerivedTypes

namespace Curvier

/-! Expressions and checks that several commands share. -/

def supportedEmoji : Expr :=
  either (fieldIs "input.emoji" "thumbs_up")
    (either (fieldIs "input.emoji" "thumbs_down")
      (either (fieldIs "input.emoji" "heart")
        (either (fieldIs "input.emoji" "laugh")
          (either (fieldIs "input.emoji" "tada") (fieldIs "input.emoji" "eyes")))))

def unsupportedEmoji : Check :=
  check "unsupported_emoji" "Choose a supported reaction." supportedEmoji

def wrongReactionSet : Check :=
  check "wrong_reaction_set" "Choose the reaction set for this comment."
    (eq (f "s.comment") (f "c.id"))

def moveParentKindAllowed : Expr := either (neg (isSet (f "input.parent"))) childIssueParentAllowed

def moveParentRootAllowed : Expr :=
  either (neg (isSet (f "input.parent"))) (eq (f "p.root") (f "i.root"))

def changedDirectPlacementAllowed : Expr := either (f "input.retired") directPlacementAllowed

def changedDirectPlacementMismatch : Check :=
  check "direct_placement_mismatch" "An active direct placement must match the item's parent."
    changedDirectPlacementAllowed

def otherPlacementAnchorAllowed : Expr :=
  either (fieldIs "q.kind" "project") (fieldIs "q.kind" "milestone")

def invalidOtherParent : Check :=
  check "invalid_other_parent" "Choose another project or milestone." otherPlacementAnchorAllowed

def otherPlacementTrackerMismatch : Check :=
  check "other_placement_tracker_mismatch" "Use an anchor in the item's tracker."
    (eq (f "i.root") (f "q.root"))

def deletedOtherPlacementAnchor : Check :=
  check "deleted_other_placement_anchor" "The other placement anchor was deleted."
    (neg (f "q.deleted"))

def otherDirectPlacementAllowed : Expr :=
  either (neg (f "input.other_direct")) (eq (f "i.parent_id") (f "q.id"))

def otherChangedPlacementAllowed : Expr :=
  either (f "input.other_retired") otherDirectPlacementAllowed

namespace Reactions

/-! ## Record types -/

def trackerCommentReaction : RecordType where
  id := "tracker_comment_reaction"
  fields := [ref "comment" "tracker_comment", fld "comment_id" .uuid true, fld "item_id" .uuid true,
    fld "actor_id" .uuid true,
    choice "emoji" ["thumbs_up", "thumbs_down", "heart", "laugh", "tada", "eyes"],
    fld "active" .bool true, fld "legacy_revision" .int true, fld "created_at" .timestamp true,
    fld "updated_at" .timestamp true]
  uniques := [["comment_id", "actor_id", "emoji"]]
  queryable := ["item_id", "comment_id"]

def trackerReactionSet : RecordType where
  id := "tracker_reaction_set"
  fields := [ref "comment" "tracker_comment", fld "tick" .int true]
  uniques := [["comment"]]

def trackerReactionReceipt : RecordType where
  id := "tracker_reaction_receipt"
  fields := [ref "comment" "tracker_comment", fld "data" .text true]

def trackerProjectMoveReceipt : RecordType where
  id := "tracker_project_move_receipt"
  fields := [ref "item" "tracker_item", fld "data" .text true]

def types : List RecordType := [
  trackerCommentReaction, trackerReactionSet, trackerReactionReceipt, trackerProjectMoveReceipt]

/-! ## Commands -/

def trackerSeedCommentReaction : Command where
  name := "tracker_seed_comment_reaction"
  roles := ["owner"]
  params := [refParam "comment" "tracker_comment", param "actor_id" .uuid, param "emoji" .enum,
    param "active" .bool, param "legacy_revision" .int, param "created_at" .timestamp,
    param "updated_at" .timestamp]
  bindings := [bindInput "c" "tracker_comment" "comment"]
  checks := [unsupportedEmoji,
    check "invalid_reaction_revision" "Supply a positive captured reaction revision."
      (atLeast (f "input.legacy_revision") 1)]
  effects := [
    .create "r" "tracker_comment_reaction" [("comment", f "c.id"), ("comment_id", f "c.id"),
      ("item_id", f "c.item"), ("actor_id", f "input.actor_id"), ("emoji", f "input.emoji"),
      ("active", f "input.active"), ("legacy_revision", f "input.legacy_revision"),
      ("created_at", f "input.created_at"), ("updated_at", f "input.updated_at")]]

def trackerStartCommentReactions : Command where
  name := "tracker_start_comment_reactions"
  params := [refParam "comment" "tracker_comment"]
  bindings := [bindInput "c" "tracker_comment" "comment", bindField "i" "tracker_item" "c" "item"]
  checks := [deletedCommentItem, deletedComment]
  effects := [.create "s" "tracker_reaction_set" [("comment", f "c.id"), ("tick", int 0)]]

def trackerCreateCommentReaction : Command where
  name := "tracker_create_comment_reaction"
  params := [refParam "comment" "tracker_comment", param "emoji" .enum,
    refParam "set" "tracker_reaction_set"]
  bindings := [bindInput "c" "tracker_comment" "comment", bindField "i" "tracker_item" "c" "item",
    bindInput "s" "tracker_reaction_set" "set"]
  checks := [deletedCommentItem, deletedComment, unsupportedEmoji, wrongReactionSet]
  effects := [.update "s" [("tick", plus "s.tick" (int 1))],
    .create "r" "tracker_comment_reaction" [("comment", f "c.id"), ("comment_id", f "c.id"),
      ("item_id", f "c.item"), ("actor_id", f "actor"), ("emoji", f "input.emoji"),
      ("active", .lit (.bool true)), ("legacy_revision", int 1), ("created_at", f "now"),
      ("updated_at", f "now")]]

def trackerToggleCommentReaction : Command where
  name := "tracker_toggle_comment_reaction"
  params := [refParam "reaction" "tracker_comment_reaction", refParam "set" "tracker_reaction_set"]
  bindings := [bindInput "r" "tracker_comment_reaction" "reaction",
    bindField "c" "tracker_comment" "r" "comment", bindField "i" "tracker_item" "c" "item",
    bindInput "s" "tracker_reaction_set" "set"]
  checks := [deletedCommentItem, deletedComment, wrongReactionSet,
    check "reaction_actor_only" "Only the person who reacted can change this reaction."
      (eq (f "r.actor_id") (f "actor"))]
  effects := [.update "s" [("tick", plus "s.tick" (int 1))],
    .update "r" [("active", neg (f "r.active")), ("updated_at", f "now")]]

def trackerRecordReactionReceipt : Command where
  name := "tracker_record_reaction_receipt"
  params := [refParam "comment" "tracker_comment", param "data" .text]
  bindings := [bindInput "c" "tracker_comment" "comment", bindField "i" "tracker_item" "c" "item"]
  checks := [deletedCommentItem, deletedComment]
  effects := [
    .create "receipt" "tracker_reaction_receipt" [("comment", f "c.id"), ("data", f "input.data")]]

def trackerMoveIssue : Command where
  name := "tracker_move_issue"
  params := [refParam "item" "tracker_item", param "title" .str false,
    param "description" .markdown false, param "priority" .int false,
    refParam "state" "tracker_state" false, param "status" .str false,
    refParam "parent" "tracker_item" false]
  bindings := [bindInput "i" "tracker_item" "item",
    bindInput "s" "tracker_state" "state" (optional := true),
    bindInput "p" "tracker_item" "parent" (optional := true)]
  checks := [emptyTitle, invalidPriority, emptyStatus, notAnActiveIssue, wrongTeam,
    invalidWorkflowState, teamIssueStatus,
    check "invalid_issue_parent" "Choose a project or milestone." moveParentKindAllowed,
    check "wrong_parent_tracker" "Choose a parent in this tracker." moveParentRootAllowed,
    deletedIssueParent, workflowStateArchiving, duplicateWorkflowTransitionRequired]
  effects := [
    .update "i" [("title", .ite (isSet (f "input.title")) (f "input.title") (f "i.title")),
      ("description", .ite (isSet (f "input.description")) (f "input.description")
          (f "i.description")),
      ("priority", .ite (isSet (f "input.priority")) (f "input.priority") (f "i.priority")),
      ("state", .ite (isSet (f "input.state")) (f "s.id") (f "i.state")),
      ("status", .ite (isSet (f "input.state")) (f "s.status")
          (.ite (isSet (f "input.status")) (f "input.status") (f "i.status"))),
      ("updated_at", f "now"), ("parent_id", f "p.id")]]

def trackerCreatePlacementV4 : Command where
  name := "tracker_create_placement_v4"
  params := [refParam "item" "tracker_item", refParam "anchor" "tracker_item", param "direct" .bool]
  bindings := [bindInput "i" "tracker_item" "item", bindInput "p" "tracker_item" "anchor"]
  checks := [notAnActiveIssue, invalidIssueParent, placementTrackerMismatch, deletedPlacementAnchor,
    directPlacementMismatch]
  effects := [
    .create "edge" "tracker_placement" [("item", f "i.id"), ("anchor", f "p.id"),
      ("position", f "i.position"), ("direct", f "input.direct")]]

def trackerChangePlacementV4 : Command where
  name := "tracker_change_placement_v4"
  params := [refParam "placement" "tracker_placement", param "direct" .bool, param "retired" .bool]
  bindings := [bindInput "e" "tracker_placement" "placement",
    bindField "i" "tracker_item" "e" "item", bindField "p" "tracker_item" "e" "anchor"]
  checks := [notAnActiveIssue, invalidIssueParent, placementTrackerMismatch, deletedPlacementAnchor,
    changedDirectPlacementMismatch]
  effects := [.update "e" [("direct", f "input.direct"), ("retired", f "input.retired")]]

def trackerCreatePlacementPairV4 : Command where
  name := "tracker_create_placement_pair_v4"
  params := [refParam "item" "tracker_item", refParam "anchor" "tracker_item", param "direct" .bool,
    refParam "other_anchor" "tracker_item", param "other_direct" .bool]
  bindings := [bindInput "i" "tracker_item" "item", bindInput "p" "tracker_item" "anchor",
    bindInput "q" "tracker_item" "other_anchor"]
  checks := [notAnActiveIssue, invalidIssueParent, placementTrackerMismatch, deletedPlacementAnchor,
    directPlacementMismatch, invalidOtherParent, otherPlacementTrackerMismatch,
    deletedOtherPlacementAnchor,
    check "same_placement_anchor" "Choose distinct placement anchors."
      (neg (eq (f "p.id") (f "q.id"))),
    check "other_direct_placement_mismatch" "A direct placement must match the item's parent."
      otherDirectPlacementAllowed]
  effects := [
    .create "edge" "tracker_placement" [("item", f "i.id"), ("anchor", f "p.id"),
      ("position", f "i.position"), ("direct", f "input.direct")],
    .create "other" "tracker_placement" [("item", f "i.id"), ("anchor", f "q.id"),
      ("position", f "i.position"), ("direct", f "input.other_direct")]]

def trackerChangePlacementPairV4 : Command where
  name := "tracker_change_placement_pair_v4"
  params := [refParam "placement" "tracker_placement", param "direct" .bool, param "retired" .bool,
    refParam "other_placement" "tracker_placement", param "other_direct" .bool,
    param "other_retired" .bool]
  bindings := [bindInput "e" "tracker_placement" "placement",
    bindField "i" "tracker_item" "e" "item", bindField "p" "tracker_item" "e" "anchor",
    bindInput "o" "tracker_placement" "other_placement", bindField "q" "tracker_item" "o" "anchor"]
  checks := [notAnActiveIssue, invalidIssueParent, placementTrackerMismatch, deletedPlacementAnchor,
    changedDirectPlacementMismatch, invalidOtherParent, otherPlacementTrackerMismatch,
    deletedOtherPlacementAnchor,
    check "same_placement_record" "Choose distinct placements." (neg (eq (f "e.id") (f "o.id"))),
    check "other_placement_item_mismatch" "Both placements must belong to the same issue."
      (eq (f "o.item") (f "i.id")),
    check "other_direct_placement_mismatch"
      "An active direct placement must match the item's parent."
      otherChangedPlacementAllowed]
  effects := [.update "e" [("direct", f "input.direct"), ("retired", f "input.retired")],
    .update "o" [("direct", f "input.other_direct"), ("retired", f "input.other_retired")]]

def trackerRecordProjectMoveReceipt : Command where
  name := "tracker_record_project_move_receipt"
  params := [refParam "item" "tracker_item", param "data" .text]
  bindings := [bindInput "i" "tracker_item" "item"]
  checks := [notAnActiveIssue]
  effects := [
    .create "receipt" "tracker_project_move_receipt" [("item", f "i.id"), ("data", f "input.data")]]

def commands : List Command := [
  trackerSeedCommentReaction, trackerStartCommentReactions, trackerCreateCommentReaction,
  trackerToggleCommentReaction, trackerRecordReactionReceipt, trackerMoveIssue,
  trackerCreatePlacementV4, trackerChangePlacementV4, trackerCreatePlacementPairV4,
  trackerChangePlacementPairV4, trackerRecordProjectMoveReceipt]

/-! ## Views -/

def trackerCommentReactionsView : View where
  name := "tracker_comment_reactions"
  root := "tracker_comment"
  member := "tracker_comment_reaction"
  relation := "comment"
  select := neg (f "root.deleted")
  reason := str "reaction"
  sort := [{ field := "emoji" }, { field := "actor_id" }]

def trackerCommentReactionSetView : View where
  name := "tracker_comment_reaction_set"
  root := "tracker_comment"
  member := "tracker_reaction_set"
  relation := "comment"
  reason := str "reaction set"

def trackerPlacementsV4View : View where
  name := "tracker_placements_v4"
  root := "tracker_item"
  member := "tracker_placement"
  relation := "anchor"
  select := neg (f "member.retired")
  reason := str "placement"
  sort := [{ field := "position" }]

def trackerDirectPlacementsV4View : View where
  name := "tracker_direct_placements_v4"
  root := "tracker_item"
  member := "tracker_placement"
  relation := "anchor"
  select := both (neg (f "member.retired")) (f "member.direct")
  reason := str "placement"
  sort := [{ field := "position" }]

def trackerItemPlacementsV4View : View where
  name := "tracker_item_placements_v4"
  root := "tracker_item"
  member := "tracker_placement"
  relation := "item"
  reason := str "placement"

def views : List View := [
  trackerCommentReactionsView, trackerCommentReactionSetView, trackerPlacementsV4View,
  trackerDirectPlacementsV4View, trackerItemPlacementsV4View]

/-! ## Conditions -/

def conditions : List Condition := [
  { id := "supported_emoji"
    meaning := "The reaction is in the tracker's emoji catalogue."
    holds := .expr supportedEmoji
    examples := [{ env := [("input.emoji", .str "heart")], holds := true },
        { env := [("input.emoji", .str "other")], holds := false }] },
  { id := "move_parent_kind_allowed"
    meaning := "An issue may move to a project or milestone, or leave its parent empty."
    holds := .expr moveParentKindAllowed
    examples := [{ env := [], holds := true },
        { env := [("input.parent", .str "P"), ("p.kind", .str "issue")], holds := false }] },
  { id := "move_parent_root_allowed"
    meaning := "A supplied parent belongs to the issue's tracker."
    holds := .expr moveParentRootAllowed
    examples := [{ env := [], holds := true },
        { env := [("input.parent", .str "P"), ("i.root", .str "A"), ("p.root", .str "B")]
          holds := false }] },
  { id := "changed_direct_placement_allowed"
    meaning := "A live direct placement must match the current parent."
    holds := .expr changedDirectPlacementAllowed
    examples := [{ env := [("input.retired", .bool true)], holds := true },
        { env := [("input.direct", .bool true), ("i.parent_id", .str "A"), ("p.id", .str "B")]
          holds := false }] },
  { id := "other_placement_anchor_allowed"
    meaning := "The other anchor is a project or milestone."
    holds := .expr otherPlacementAnchorAllowed
    examples := [{ env := [("q.kind", .str "project")], holds := true },
        { env := [("q.kind", .str "issue")], holds := false }] },
  { id := "other_direct_placement_allowed"
    meaning := "The other placement is inherited or matches the current parent."
    holds := .expr otherDirectPlacementAllowed
    examples := [{ env := [("input.other_direct", .bool false)], holds := true },
        { env := [("input.other_direct", .bool true), ("i.parent_id", .str "A"), ("q.id", .str "B")]
          holds := false }] },
  { id := "other_changed_placement_allowed"
    meaning := "The other live direct placement must match the current parent."
    holds := .expr otherChangedPlacementAllowed
    examples := [{ env := [("input.other_retired", .bool true)], holds := true },
        { env := [("input.other_direct", .bool true), ("i.parent_id", .str "A"), ("q.id", .str "B")]
          holds := false }] }]

/-! ## Decisions -/

def decisions : List AppDecision := [
  { id := "tracker_move_issue_title"
    question := "Which source does the title choice select when empty text counts as supplied?"
    purpose := "Use the supplied title, even when empty, or keep the stored title if omitted, with a separate check that rejects empty titles."
    command := "tracker_move_issue"
    decides := .value "i" "title"
    outcomes := [
        { name := "Use supplied title"
          when := .cond "title_supplied"
          value := some (f "input.title") }]
    otherwise := { name := "Keep the current title", value := some (f "i.title") } },
  { id := "tracker_move_issue_description"
    question := "Which description should the issue store?"
    purpose := "A supplied empty description clears the existing text, and omitting the description keeps the existing text."
    command := "tracker_move_issue"
    decides := .value "i" "description"
    outcomes := [
        { name := "Use supplied description"
          when := .cond "description_supplied"
          value := some (f "input.description") }]
    otherwise := { name := "Keep the current description", value := some (f "i.description") } },
  { id := "tracker_move_issue_priority"
    question := "Which priority should the issue store?"
    purpose := "A supplied priority of zero clears the priority, and omitting the priority keeps its current value."
    command := "tracker_move_issue"
    decides := .value "i" "priority"
    outcomes := [
        { name := "Use supplied priority"
          when := .cond "priority_supplied"
          value := some (f "input.priority") }]
    otherwise := { name := "Keep the current priority", value := some (f "i.priority") } },
  { id := "tracker_move_issue_state"
    question := "Which workflow state should the issue store?"
    purpose := "Allow the caller to set the issue workflow state when supplied."
    command := "tracker_move_issue"
    decides := .value "i" "state"
    outcomes := [
        { name := "Use supplied workflow state"
          when := .cond "state_supplied"
          value := some (f "s.id") }]
    otherwise := { name := "Keep the current workflow state", value := some (f "i.state") } },
  { id := "tracker_move_issue_status"
    question := "Which compatibility status should the issue store?"
    purpose := "Select the supplied workflow state's status first, then the supplied teamless status, and keep the stored status when both inputs are missing."
    command := "tracker_move_issue"
    decides := .value "i" "status"
    outcomes := [
        { name := "Use the selected workflow state's status"
          when := .cond "state_supplied"
          value := some (f "s.status") },
        { name := "Use the supplied teamless status"
          when := .cond "status_supplied"
          value := some (f "input.status") }]
    otherwise := { name := "Keep the current status", value := some (f "i.status") } }]

/-! ## Labels and purposes -/

def notes : List Note := [
  label (.field "tracker_comment_reaction" "comment") "Comment receiving the reaction",
  label (.field "tracker_comment_reaction" "comment_id") "Comment identifier",
  label (.field "tracker_comment_reaction" "item_id") "Discussion item identifier",
  label (.field "tracker_comment_reaction" "actor_id") "Person who reacted",
  label (.field "tracker_comment_reaction" "emoji") "Reaction emoji",
  label (.field "tracker_comment_reaction" "active") "Reaction is active",
  { subject := .field "tracker_comment_reaction" "legacy_revision"
    label := "Original reaction revision"
    unit := some "revisions" },
  label (.field "tracker_comment_reaction" "created_at") "Created at" "microseconds",
  label (.field "tracker_comment_reaction" "updated_at") "Updated at" "microseconds",
  label (.field "tracker_reaction_set" "comment") "Comment receiving reactions",
  label (.field "tracker_reaction_set" "tick") "Reaction set changes" "changes",
  label (.field "tracker_reaction_receipt" "comment") "Comment receiving the reaction",
  label (.field "tracker_reaction_receipt" "data") "Receipt snapshot",
  label (.field "tracker_project_move_receipt" "item") "Issue being moved",
  label (.field "tracker_project_move_receipt" "data") "Receipt snapshot",
  label (.field "tracker_placement" "retired") "Placement is retired",
  label (.input "tracker_create_placement_v4" "item") "Issue to place",
  label (.input "tracker_create_placement_v4" "anchor") "Placement anchor",
  label (.input "tracker_create_placement_v4" "direct") "Placement is direct",
  label (.input "tracker_create_placement_pair_v4" "item") "Issue to place",
  label (.input "tracker_create_placement_pair_v4" "anchor") "Placement anchor",
  label (.input "tracker_create_placement_pair_v4" "direct") "Placement is direct",
  label (.input "tracker_change_placement_v4" "placement") "Existing placement",
  label (.input "tracker_change_placement_v4" "direct") "Placement is direct",
  label (.input "tracker_change_placement_v4" "retired") "Placement is retired",
  label (.input "tracker_change_placement_pair_v4" "placement") "Existing placement",
  label (.input "tracker_change_placement_pair_v4" "direct") "Placement is direct",
  label (.input "tracker_change_placement_pair_v4" "retired") "Placement is retired",
  label (.input "tracker_seed_comment_reaction" "comment") "Comment receiving the reaction",
  label (.input "tracker_seed_comment_reaction" "actor_id") "Person who reacted",
  label (.input "tracker_seed_comment_reaction" "emoji") "Reaction emoji",
  label (.input "tracker_seed_comment_reaction" "active") "Reaction is active",
  { subject := .input "tracker_seed_comment_reaction" "legacy_revision"
    label := "Original reaction revision"
    unit := some "revisions" },
  label (.input "tracker_seed_comment_reaction" "created_at") "Created at" "microseconds",
  label (.input "tracker_seed_comment_reaction" "updated_at") "Updated at" "microseconds",
  label (.input "tracker_start_comment_reactions" "comment") "Comment receiving reactions",
  label (.input "tracker_create_comment_reaction" "comment") "Comment receiving the reaction",
  label (.input "tracker_create_comment_reaction" "emoji") "Reaction emoji",
  label (.input "tracker_create_comment_reaction" "set") "Comment reaction set",
  label (.input "tracker_toggle_comment_reaction" "reaction") "Reaction to toggle",
  label (.input "tracker_toggle_comment_reaction" "set") "Comment reaction set",
  label (.input "tracker_record_reaction_receipt" "comment") "Comment receiving the reaction",
  label (.input "tracker_record_reaction_receipt" "data") "Receipt snapshot",
  label (.input "tracker_move_issue" "item") "Issue to move",
  label (.input "tracker_move_issue" "parent") "Destination project or milestone",
  label (.input "tracker_move_issue" "title") "Issue title",
  label (.input "tracker_move_issue" "description") "Issue description",
  label (.input "tracker_move_issue" "priority") "Issue priority" "priority levels",
  label (.input "tracker_move_issue" "state") "Destination workflow state",
  label (.input "tracker_move_issue" "status") "Teamless issue status",
  label (.input "tracker_create_placement_pair_v4" "other_anchor") "Other placement anchor",
  label (.input "tracker_create_placement_pair_v4" "other_direct") "Other placement is direct",
  label (.input "tracker_change_placement_pair_v4" "other_placement") "Other existing placement",
  label (.input "tracker_change_placement_pair_v4" "other_direct") "Other placement is direct",
  label (.input "tracker_change_placement_pair_v4" "other_retired") "Other placement is retired",
  label (.input "tracker_record_project_move_receipt" "item") "Issue being moved",
  label (.input "tracker_record_project_move_receipt" "data") "Receipt snapshot",
  { subject := .command "tracker_seed_comment_reaction"
    purpose := "Restore the original reaction and its revision." },
  { subject := .command "tracker_start_comment_reactions"
    purpose := "Establish the comment's reaction set revision." },
  { subject := .command "tracker_create_comment_reaction"
    purpose := "Add the person's first reaction of this kind to a comment." },
  { subject := .command "tracker_toggle_comment_reaction"
    purpose := "Switch the person's existing reaction on or off." },
  { subject := .command "tracker_record_reaction_receipt"
    purpose := "Retain the resulting reaction summary for an exact retry." },
  { subject := .command "tracker_move_issue"
    purpose := "Move the issue to a project or milestone, or clear its parent, while saving any other edits together." },
  { subject := .command "tracker_create_placement_v4"
    purpose := "Record a placement produced by the issue's move." },
  { subject := .command "tracker_change_placement_v4"
    purpose := "Retire an obsolete placement or reuse it when the issue moves back." },
  { subject := .command "tracker_create_placement_pair_v4"
    purpose := "Record two placements produced by the same issue move." },
  { subject := .command "tracker_change_placement_pair_v4"
    purpose := "Change two saved placements of the same issue together." },
  { subject := .command "tracker_record_project_move_receipt"
    purpose := "Keep the original placement change available for an exact retry." },
  { subject := .view "tracker_comment_reactions"
    purpose := "Read the comment's reactions and retain each person's last revision." },
  purpose (.view "tracker_comment_reaction_set") "Read the comment's current reaction set revision.",
  { subject := .view "tracker_placements_v4"
    purpose := "Read current direct and inherited children in tracker order." },
  purpose (.view "tracker_direct_placements_v4") "Read current immediate children in tracker order.",
  { subject := .view "tracker_item_placements_v4"
    purpose := "Read the issue's current and retired placements for a consistent move." }]

/-! ## Flows -/

def flows : List Flow := [
  { id := "react_to_tracker_comment"
    name := "React to a comment"
    sentence := "A tracker member adds a reaction or toggles their existing reaction."
    main := false
    starts := .actor "tracker_member"
    ends := [.field "tracker_comment_reaction" "active"] },
  { id := "move_tracker_issue"
    name := "Move an issue"
    sentence := "A tracker member moves an issue and can save its other edits at the same time."
    main := false
    starts := .actor "tracker_member"
    ends := [.field "tracker_item" "parent_id"]
    decisions := ["tracker_move_issue_title", "tracker_move_issue_description",
        "tracker_move_issue_priority", "tracker_move_issue_state", "tracker_move_issue_status"] }]

end Reactions

end Curvier
