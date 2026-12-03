import Tracker.Cycles

/-!
# Assignees, relations and board columns

Workspace members, assigning an issue with its history, related, blocking and duplicate
links between issues, and the board's status columns with their counts.
-/

open Memex Memex.KernelApp Memex.KernelAppStd Memex.DerivedTypes

namespace Curvier

/-! Expressions and checks that several commands share. -/

def issuePropertiesSealed : Check :=
  check "issue_properties_sealed" "The imported issue properties are already serving."
    (neg (f "g.ready"))

def issuePropertiesWorkspaceMismatch : Check :=
  check "issue_properties_workspace_mismatch" "Use the issue properties for this workspace."
    (eq (f "i.root") (f "g.root"))

def importedAssignmentMemberAllowed : Expr :=
  either (neg (isSet (f "input.member"))) (eq (f "m.root") (f "i.root"))

def issuePropertiesLoading : Check :=
  check "issue_properties_loading" "Wait for the imported issue properties to finish loading."
    (f "g.ready")

def assigneeNotMember : Check :=
  check "assignee_not_member" "Choose a member of this workspace." (eq (f "m.root") (f "i.root"))

def assignmentChanged : Check :=
  check "assignment_changed" "Assignment changed. Reload the issue and try again."
    (eq (f "input.expected_revision") (f "a.revision"))

def assignmentRevisionExhausted : Check :=
  check "assignment_revision_exhausted" "This assignment cannot accept another revision."
    (lt (f "a.revision") (int 9223372036854775807))

def relationSourceWorkspace : Check :=
  check "relation_source_workspace" "Choose a source in this workspace."
    (eq (f "s.root") (f "g.root"))

def relationTargetWorkspace : Check :=
  check "relation_target_workspace" "Choose a target in this workspace."
    (eq (f "t.root") (f "g.root"))

def selfRelation : Check :=
  check "self_relation" "Choose two different issues." (neg (eq (f "s.id") (f "t.id")))

def relationSourceKind : Check :=
  check "relation_source_kind" "Choose an issue as the source." (fieldIs "s.kind" "issue")

def relationTargetKind : Check :=
  check "relation_target_kind" "Choose an issue as the target." (fieldIs "t.kind" "issue")

def relationsSealed : Check :=
  check "relations_sealed" "The captured issue relations are already serving." (neg (f "g.ready"))

def relationSourceDeleted : Check :=
  check "relation_source_deleted" "Choose a source issue that has not been deleted."
    (neg (f "s.deleted"))

def relationTargetDeleted : Check :=
  check "relation_target_deleted" "Choose a target issue that has not been deleted."
    (neg (f "t.deleted"))

def relationsLoading : Check :=
  check "relations_loading" "Wait for the captured issue relations to finish loading." (f "g.ready")

def relationWorkspace : Check :=
  check "relation_workspace" "Choose a relation in this workspace." (eq (f "r.root") (f "g.root"))

def relationKindReadOnly : Check :=
  check "relation_kind_read_only" "Only related links can be changed here."
    (fieldIs "r.kind" "related")

def staleRelationRevision : Check :=
  check "stale_relation_revision" "Reload the relation before changing it."
    (eq (f "r.revision") (f "input.expected_revision"))

def relationRemoved : Check :=
  check "relation_removed" "This relation is already removed." (f "r.active")

def relationActive : Check :=
  check "relation_active" "This relation is already active." (neg (f "r.active"))

def agentMemberClosed : Expr :=
  either (fieldIs "member.status" "done") (fieldIs "member.status" "canceled")

def trackerBoardCanonicalStatus : Expr :=
  either (either (fieldIs "member.status" "backlog") (fieldIs "member.status" "todo"))
    (either (either (fieldIs "member.status" "in_progress") (fieldIs "member.status" "in_review"))
      agentMemberClosed)

namespace Assignments

/-! ## Record types -/

def trackerIssuePropertiesGate : RecordType where
  id := "tracker_issue_properties_gate"
  fields := [ref "root" "tracker_root", fld "ready" .bool true, fld "sequence" .int true]
  uniques := [["root"]]

def trackerMember : RecordType where
  id := "tracker_member"
  fields := [ref "root" "tracker_root", fld "root_id" .uuid true, fld "user_id" .uuid true,
    fld "joined_at" .timestamp true, fld "position" .int true]
  uniques := [["root", "user_id"], ["root", "position"]]
  queryable := ["root_id", "user_id", "position", "root", "joined_at"]

def trackerIssueAssignment : RecordType where
  id := "tracker_issue_assignment"
  fields := [ref "root" "tracker_root", fld "root_id" .uuid true, ref "item" "tracker_item",
    fld "item_id" .uuid true, ref "member" "tracker_member" false, fld "assignee_id" .uuid,
    fld "revision" .int true, fld "created_at" .timestamp true, fld "updated_at" .timestamp true]
  uniques := [["item_id"]]
  queryable := ["root_id", "item_id", "assignee_id", "root", "item"]

def trackerIssueAssignmentEvent : RecordType where
  id := "tracker_issue_assignment_event"
  fields := [ref "root" "tracker_root", fld "root_id" .uuid true, ref "item" "tracker_item",
    fld "item_id" .uuid true, ref "assignment" "tracker_issue_assignment", fld "assignee_id" .uuid,
    fld "previous_assignee_id" .uuid, fld "revision" .int true,
    fld "assignment_created_at" .timestamp true, fld "updated_at" .timestamp true,
    fld "actor_id" .uuid true, fld "mutation_id" .uuid true, fld "position" .int true]
  uniques := [["root", "position"]]
  queryable := ["root_id", "item_id", "position", "root", "item", "updated_at"]

def trackerIssueRelationSet : RecordType where
  id := "tracker_issue_relation_set"
  fields := [ref "root" "tracker_root", fld "ready" .bool true]
  uniques := [["root"]]

def trackerIssueRelation : RecordType where
  id := "tracker_issue_relation"
  fields := [ref "root" "tracker_root", ref "source" "tracker_item", ref "target" "tracker_item",
    choice "kind" ["related", "blocks", "duplicate"], fld "source_key" .int true,
    fld "target_key" .int true, fld "capture_id" .uuid, fld "active" .bool true,
    fld "revision" .int true, fld "note" .text, fld "created_by" .uuid true,
    fld "created_at" .timestamp true, fld "updated_at" .timestamp true,
    ref "change_note" "tracker_relation_change_note" false]
  uniques := [["kind", "source_key", "target_key"]]
  queryable := ["source", "target", "kind"]

def types : List RecordType := [
  trackerIssuePropertiesGate, trackerMember, trackerIssueAssignment, trackerIssueAssignmentEvent,
  trackerIssueRelationSet, trackerIssueRelation]

/-! ## Counts -/

def rollups : List RelationRollup := [
  rollup "tracker_root_board_backlog_count" "tracker_root" "board_backlog_count" "tracker_item"
    "root" .count
    (filter := some (both (both (neg (f "deleted")) (fieldIs "kind" "issue"))
        (fieldIs "status" "backlog"))),
  rollup "tracker_root_board_todo_count" "tracker_root" "board_todo_count" "tracker_item" "root"
    .count
    (filter := some (both (both (neg (f "deleted")) (fieldIs "kind" "issue"))
        (fieldIs "status" "todo"))),
  rollup "tracker_root_board_in_progress_count" "tracker_root" "board_in_progress_count"
    "tracker_item" "root" .count
    (filter := some (both (both (neg (f "deleted")) (fieldIs "kind" "issue"))
        (fieldIs "status" "in_progress"))),
  rollup "tracker_root_board_in_review_count" "tracker_root" "board_in_review_count" "tracker_item"
    "root" .count
    (filter := some (both (both (neg (f "deleted")) (fieldIs "kind" "issue"))
        (fieldIs "status" "in_review"))),
  rollup "tracker_root_board_done_count" "tracker_root" "board_done_count" "tracker_item" "root"
    .count
    (filter := some (both (both (neg (f "deleted")) (fieldIs "kind" "issue"))
        (fieldIs "status" "done"))),
  rollup "tracker_root_board_canceled_count" "tracker_root" "board_canceled_count" "tracker_item"
    "root" .count
    (filter := some (both (both (neg (f "deleted")) (fieldIs "kind" "issue"))
        (fieldIs "status" "canceled"))),
  rollup "tracker_root_board_other_count" "tracker_root" "board_other_count" "tracker_item" "root"
    .count
    (filter := some (both (both (neg (f "deleted")) (fieldIs "kind" "issue"))
        (neg
          (either (either (fieldIs "status" "backlog") (fieldIs "status" "todo"))
            (either (either (fieldIs "status" "in_progress") (fieldIs "status" "in_review"))
              (either (fieldIs "status" "done") (fieldIs "status" "canceled")))))))]

/-! ## Commands -/

def trackerStartIssueProperties : Command where
  name := "tracker_start_issue_properties"
  roles := ["owner"]
  params := [refParam "root" "tracker_root"]
  bindings := [bindInput "r" "tracker_root" "root"]
  effects := [
    .create "gate" "tracker_issue_properties_gate" [("root", f "r.id"),
      ("ready", .lit (.bool false)), ("sequence", int 0)]]

def trackerFinishIssueProperties : Command where
  name := "tracker_finish_issue_properties"
  roles := ["owner"]
  params := [refParam "gate" "tracker_issue_properties_gate"]
  bindings := [bindInput "g" "tracker_issue_properties_gate" "gate"]
  checks := [issuePropertiesSealed]
  effects := [.update "g" [("ready", .lit (.bool true))]]

def trackerSeedMember : Command where
  name := "tracker_seed_member"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "gate" "tracker_issue_properties_gate",
    param "user_id" .uuid, param "joined_at" .timestamp, param "position" .int]
  bindings := [bindInput "r" "tracker_root" "root",
    bindInput "g" "tracker_issue_properties_gate" "gate"]
  checks := [
    check "issue_properties_workspace_mismatch" "Use the issue properties for this workspace."
      (eq (f "r.id") (f "g.root")),
    issuePropertiesSealed,
    check "invalid_member_position" "Supply the member's original positive directory position."
      (atLeast (f "input.position") 1)]
  effects := [
    .create "m" "tracker_member" [("root", f "r.id"), ("root_id", f "r.id"),
      ("user_id", f "input.user_id"), ("joined_at", f "input.joined_at"),
      ("position", f "input.position")]]

def trackerSeedIssueAssignment : Command where
  name := "tracker_seed_issue_assignment"
  roles := ["owner"]
  params := [refParam "item" "tracker_item", refParam "gate" "tracker_issue_properties_gate",
    refParam "member" "tracker_member" false, param "revision" .int, param "created_at" .timestamp,
    param "updated_at" .timestamp]
  bindings := [bindInput "i" "tracker_item" "item",
    bindInput "g" "tracker_issue_properties_gate" "gate",
    bindInput "m" "tracker_member" "member" (optional := true)]
  checks := [issuePropertiesWorkspaceMismatch, issuePropertiesSealed,
    check "assignee_not_member" "Choose a member of this workspace." importedAssignmentMemberAllowed,
    check "seed_assignment_issue_kind" "The imported assignment must belong to an issue."
      (fieldIs "i.kind" "issue"),
    check "invalid_assignment_revision" "Supply the assignment's original positive revision."
      (atLeast (f "input.revision") 1)]
  effects := [
    .create "a" "tracker_issue_assignment" [("root", f "i.root"), ("root_id", f "i.root"),
      ("item", f "i.id"), ("item_id", f "i.id"), ("created_at", f "input.created_at"),
      ("member", f "m.id"), ("assignee_id", f "m.user_id"), ("revision", f "input.revision"),
      ("updated_at", f "input.updated_at")]]

def trackerCreateIssueAssignment : Command where
  name := "tracker_create_issue_assignment"
  roles := ["owner"]
  params := [refParam "item" "tracker_item", refParam "member" "tracker_member",
    refParam "gate" "tracker_issue_properties_gate", param "expected_revision" .int,
    param "actor_id" .uuid, param "mutation_id" .uuid]
  bindings := [bindInput "i" "tracker_item" "item",
    bindInput "g" "tracker_issue_properties_gate" "gate", bindInput "m" "tracker_member" "member"]
  checks := [notAnActiveIssue, issuePropertiesWorkspaceMismatch, issuePropertiesLoading,
    assigneeNotMember,
    check "assignment_changed" "Assignment changed. Reload the issue and try again."
      (eq (f "input.expected_revision") (int 0))]
  effects := [
    .create "a" "tracker_issue_assignment" [("root", f "i.root"), ("root_id", f "i.root"),
      ("item", f "i.id"), ("item_id", f "i.id"), ("created_at", f "now"), ("member", f "m.id"),
      ("assignee_id", f "m.user_id"), ("revision", int 1), ("updated_at", f "now")],
    .create "event" "tracker_issue_assignment_event" [("root", f "i.root"), ("root_id", f "i.root"),
      ("item", f "i.id"), ("item_id", f "i.id"), ("assignment", f "a.id"),
      ("assignee_id", f "m.user_id"), ("previous_assignee_id", .lit .none), ("revision", int 1),
      ("assignment_created_at", f "now"), ("updated_at", f "now"), ("actor_id", f "input.actor_id"),
      ("mutation_id", f "input.mutation_id"), ("position", plus "g.sequence" (int 1))],
    .update "g" [("sequence", plus "g.sequence" (int 1))]]

def trackerSetIssueAssignment : Command where
  name := "tracker_set_issue_assignment"
  roles := ["owner"]
  params := [refParam "assignment" "tracker_issue_assignment", refParam "member" "tracker_member",
    refParam "gate" "tracker_issue_properties_gate", param "expected_revision" .int,
    param "actor_id" .uuid, param "mutation_id" .uuid]
  bindings := [bindInput "a" "tracker_issue_assignment" "assignment",
    bindField "i" "tracker_item" "a" "item", bindInput "g" "tracker_issue_properties_gate" "gate",
    bindInput "m" "tracker_member" "member"]
  checks := [notAnActiveIssue, issuePropertiesWorkspaceMismatch, issuePropertiesLoading,
    assignmentChanged, assignmentRevisionExhausted,
    check "assignment_unchanged" "The issue already has that assignee."
      (neg (eq (f "a.member") (f "m.id"))),
    assigneeNotMember]
  effects := [
    .create "event" "tracker_issue_assignment_event" [("root", f "i.root"), ("root_id", f "i.root"),
      ("item", f "i.id"), ("item_id", f "i.id"), ("assignment", f "a.id"),
      ("assignee_id", f "m.user_id"), ("previous_assignee_id", f "a.assignee_id"),
      ("revision", plus "a.revision" (int 1)), ("assignment_created_at", f "a.created_at"),
      ("updated_at", f "now"), ("actor_id", f "input.actor_id"),
      ("mutation_id", f "input.mutation_id"), ("position", plus "g.sequence" (int 1))],
    .update "a" [("member", f "m.id"), ("assignee_id", f "m.user_id"),
      ("revision", plus "a.revision" (int 1)), ("updated_at", f "now")],
    .update "g" [("sequence", plus "g.sequence" (int 1))]]

def trackerClearIssueAssignment : Command where
  name := "tracker_clear_issue_assignment"
  roles := ["owner"]
  params := [refParam "assignment" "tracker_issue_assignment",
    refParam "gate" "tracker_issue_properties_gate", param "expected_revision" .int,
    param "actor_id" .uuid, param "mutation_id" .uuid]
  bindings := [bindInput "a" "tracker_issue_assignment" "assignment",
    bindField "i" "tracker_item" "a" "item", bindInput "g" "tracker_issue_properties_gate" "gate"]
  checks := [notAnActiveIssue, issuePropertiesWorkspaceMismatch, issuePropertiesLoading,
    assignmentChanged, assignmentRevisionExhausted,
    check "assignment_unchanged" "The issue already has that assignee." (isSet (f "a.member"))]
  effects := [
    .create "event" "tracker_issue_assignment_event" [("root", f "i.root"), ("root_id", f "i.root"),
      ("item", f "i.id"), ("item_id", f "i.id"), ("assignment", f "a.id"),
      ("assignee_id", .lit .none), ("previous_assignee_id", f "a.assignee_id"),
      ("revision", plus "a.revision" (int 1)), ("assignment_created_at", f "a.created_at"),
      ("updated_at", f "now"), ("actor_id", f "input.actor_id"),
      ("mutation_id", f "input.mutation_id"), ("position", plus "g.sequence" (int 1))],
    .update "a" [("member", .lit .none), ("assignee_id", .lit .none),
      ("revision", plus "a.revision" (int 1)), ("updated_at", f "now")],
    .update "g" [("sequence", plus "g.sequence" (int 1))]]

def trackerStartIssueRelations : Command where
  name := "tracker_start_issue_relations"
  roles := ["owner"]
  params := [refParam "root" "tracker_root"]
  bindings := [bindInput "r" "tracker_root" "root"]
  effects := [
    .create "g" "tracker_issue_relation_set" [("root", f "r.id"), ("ready", .lit (.bool false))]]

def trackerSeedIssueRelation : Command where
  name := "tracker_seed_issue_relation"
  roles := ["owner"]
  params := [refParam "set" "tracker_issue_relation_set", refParam "source" "tracker_item",
    refParam "target" "tracker_item", param "kind" .enum, param "capture_id" .uuid,
    param "active" .bool, param "revision" .int, param "created_by" .uuid,
    param "created_at" .timestamp, param "updated_at" .timestamp]
  bindings := [bindInput "g" "tracker_issue_relation_set" "set",
    bindInput "s" "tracker_item" "source", bindInput "t" "tracker_item" "target"]
  checks := [relationSourceWorkspace, relationTargetWorkspace, selfRelation, relationSourceKind,
    relationTargetKind, relationsSealed,
    check "invalid_relation_revision" "Supply a positive captured relation revision."
      (atLeast (f "input.revision") 1)]
  effects := [
    .create "r" "tracker_issue_relation" [("root", f "g.root"), ("source", f "s.id"),
      ("target", f "t.id"),
      ("source_key", .ite (fieldIs "input.kind" "related") (.min (f "s.position") (f "t.position"))
          (f "s.position")),
      ("target_key", .ite (fieldIs "input.kind" "related") (.max (f "s.position") (f "t.position"))
          (f "t.position")),
      ("kind", f "input.kind"), ("capture_id", f "input.capture_id"), ("active", f "input.active"),
      ("revision", f "input.revision"), ("created_by", f "input.created_by"),
      ("created_at", f "input.created_at"), ("updated_at", f "input.updated_at")]]

def trackerSealIssueRelations : Command where
  name := "tracker_seal_issue_relations"
  roles := ["owner"]
  params := [refParam "set" "tracker_issue_relation_set"]
  bindings := [bindInput "g" "tracker_issue_relation_set" "set"]
  checks := [relationsSealed]
  effects := [.update "g" [("ready", .lit (.bool true))]]

def trackerCreateIssueRelation : Command where
  name := "tracker_create_issue_relation"
  params := [refParam "set" "tracker_issue_relation_set", refParam "source" "tracker_item",
    refParam "target" "tracker_item", param "note" .text false]
  bindings := [bindInput "g" "tracker_issue_relation_set" "set",
    bindInput "s" "tracker_item" "source", bindInput "t" "tracker_item" "target"]
  checks := [relationSourceWorkspace, relationTargetWorkspace, selfRelation, relationSourceKind,
    relationTargetKind, relationSourceDeleted, relationTargetDeleted, relationsLoading]
  effects := [
    .create "r" "tracker_issue_relation" [("root", f "g.root"), ("source", f "s.id"),
      ("target", f "t.id"), ("kind", str "related"),
      ("source_key", .min (f "s.position") (f "t.position")),
      ("target_key", .max (f "s.position") (f "t.position")), ("active", .lit (.bool true)),
      ("revision", int 1), ("note", f "input.note"), ("created_by", f "actor"),
      ("created_at", f "now"), ("updated_at", f "now")]]

def trackerRemoveIssueRelation : Command where
  name := "tracker_remove_issue_relation"
  params := [refParam "set" "tracker_issue_relation_set",
    refParam "relation" "tracker_issue_relation", param "expected_revision" .int,
    param "note" .text false]
  bindings := [bindInput "g" "tracker_issue_relation_set" "set",
    bindInput "r" "tracker_issue_relation" "relation"]
  checks := [relationsLoading, relationWorkspace, relationKindReadOnly, staleRelationRevision,
    relationRemoved]
  effects := [
    .update "r" [("active", .lit (.bool false)), ("revision", plus "r.revision" (int 1)),
      ("note", f "input.note"), ("updated_at", f "now")]]

def trackerRestoreIssueRelation : Command where
  name := "tracker_restore_issue_relation"
  params := [refParam "set" "tracker_issue_relation_set",
    refParam "relation" "tracker_issue_relation", param "expected_revision" .int,
    param "note" .text false]
  bindings := [bindInput "g" "tracker_issue_relation_set" "set",
    bindInput "r" "tracker_issue_relation" "relation", bindField "s" "tracker_item" "r" "source",
    bindField "t" "tracker_item" "r" "target"]
  checks := [relationsLoading, relationWorkspace, relationKindReadOnly, staleRelationRevision,
    relationActive, relationSourceDeleted, relationTargetDeleted]
  effects := [
    .update "r" [("active", .lit (.bool true)), ("revision", plus "r.revision" (int 1)),
      ("note", f "input.note"), ("updated_at", f "now")]]

def commands : List Command := [
  trackerStartIssueProperties, trackerFinishIssueProperties, trackerSeedMember,
  trackerSeedIssueAssignment, trackerCreateIssueAssignment, trackerSetIssueAssignment,
  trackerClearIssueAssignment, trackerStartIssueRelations, trackerSeedIssueRelation,
  trackerSealIssueRelations, trackerCreateIssueRelation, trackerRemoveIssueRelation,
  trackerRestoreIssueRelation]

/-! ## Views -/

def trackerMembersView : View where
  name := "tracker_members"
  root := "tracker_root"
  member := "tracker_member"
  relation := "root"
  reason := str "workspace member"
  sort := [{ field := "position" }]

def trackerItemIssueAssignmentView : View where
  name := "tracker_item_issue_assignment"
  root := "tracker_item"
  member := "tracker_issue_assignment"
  relation := "item"
  reason := str "issue assignment"

def trackerRootIssueAssignmentsView : View where
  name := "tracker_root_issue_assignments"
  root := "tracker_root"
  member := "tracker_issue_assignment"
  relation := "root"
  reason := str "issue assignment"
  sort := [{ field := "item_id" }]

def trackerIssueAssignmentEventsView : View where
  name := "tracker_issue_assignment_events"
  root := "tracker_root"
  member := "tracker_issue_assignment_event"
  relation := "root"
  reason := str "assignment event"
  sort := [{ field := "position" }]

def trackerItemIssueAssignmentEventsView : View where
  name := "tracker_item_issue_assignment_events"
  root := "tracker_item"
  member := "tracker_issue_assignment_event"
  relation := "item"
  reason := str "assignment event"
  sort := [{ field := "position" }]

def trackerIssueRelationsFromView : View where
  name := "tracker_issue_relations_from"
  root := "tracker_item"
  member := "tracker_issue_relation"
  relation := "source"
  reason := f "member.kind"
  sort := [{ field := "created_at" }]

def trackerIssueRelationsToView : View where
  name := "tracker_issue_relations_to"
  root := "tracker_item"
  member := "tracker_issue_relation"
  relation := "target"
  reason := f "member.kind"
  sort := [{ field := "created_at" }]

def trackerIssueActiveBlockersView : View where
  name := "tracker_issue_active_blockers"
  root := "tracker_item"
  member := "tracker_issue_relation"
  relation := "target"
  select := both (fieldIs "member.kind" "blocks") (f "member.active")
  reason := str "active blocker"
  sort := [{ field := "created_at" }]

def trackerAllIssueRelationsView : View where
  name := "tracker_all_issue_relations"
  root := "tracker_root"
  member := "tracker_issue_relation"
  relation := "root"
  reason := f "member.kind"
  sort := [{ field := "created_at" }]

def trackerBoardBacklogCreatedView : View where
  name := "tracker_board_backlog_created"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (fieldIs "member.status" "backlog")
  reason := str "backlog"
  sort := [{ field := "position" }]

def trackerBoardBacklogUpdatedView : View where
  name := "tracker_board_backlog_updated"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (fieldIs "member.status" "backlog")
  reason := str "backlog"
  sort := [{ field := "updated_at", descending := true }]

def trackerBoardTodoCreatedView : View where
  name := "tracker_board_todo_created"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (fieldIs "member.status" "todo")
  reason := str "todo"
  sort := [{ field := "position" }]

def trackerBoardTodoUpdatedView : View where
  name := "tracker_board_todo_updated"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (fieldIs "member.status" "todo")
  reason := str "todo"
  sort := [{ field := "updated_at", descending := true }]

def trackerBoardInProgressCreatedView : View where
  name := "tracker_board_in_progress_created"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (fieldIs "member.status" "in_progress")
  reason := str "in_progress"
  sort := [{ field := "position" }]

def trackerBoardInProgressUpdatedView : View where
  name := "tracker_board_in_progress_updated"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (fieldIs "member.status" "in_progress")
  reason := str "in_progress"
  sort := [{ field := "updated_at", descending := true }]

def trackerBoardInReviewCreatedView : View where
  name := "tracker_board_in_review_created"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (fieldIs "member.status" "in_review")
  reason := str "in_review"
  sort := [{ field := "position" }]

def trackerBoardInReviewUpdatedView : View where
  name := "tracker_board_in_review_updated"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (fieldIs "member.status" "in_review")
  reason := str "in_review"
  sort := [{ field := "updated_at", descending := true }]

def trackerBoardDoneCreatedView : View where
  name := "tracker_board_done_created"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (fieldIs "member.status" "done")
  reason := str "done"
  sort := [{ field := "position" }]

def trackerBoardDoneUpdatedView : View where
  name := "tracker_board_done_updated"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (fieldIs "member.status" "done")
  reason := str "done"
  sort := [{ field := "updated_at", descending := true }]

def trackerBoardCanceledCreatedView : View where
  name := "tracker_board_canceled_created"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (fieldIs "member.status" "canceled")
  reason := str "canceled"
  sort := [{ field := "position" }]

def trackerBoardCanceledUpdatedView : View where
  name := "tracker_board_canceled_updated"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (fieldIs "member.status" "canceled")
  reason := str "canceled"
  sort := [{ field := "updated_at", descending := true }]

def trackerBoardOtherCreatedView : View where
  name := "tracker_board_other_created"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (neg trackerBoardCanonicalStatus)
  reason := str "other"
  sort := [{ field := "position" }]

def trackerBoardOtherUpdatedView : View where
  name := "tracker_board_other_updated"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (neg trackerBoardCanonicalStatus)
  reason := str "other"
  sort := [{ field := "updated_at", descending := true }]

def views : List View := [
  trackerMembersView, trackerItemIssueAssignmentView, trackerRootIssueAssignmentsView,
  trackerIssueAssignmentEventsView, trackerItemIssueAssignmentEventsView,
  trackerIssueRelationsFromView, trackerIssueRelationsToView, trackerIssueActiveBlockersView,
  trackerAllIssueRelationsView, trackerBoardBacklogCreatedView, trackerBoardBacklogUpdatedView,
  trackerBoardTodoCreatedView, trackerBoardTodoUpdatedView, trackerBoardInProgressCreatedView,
  trackerBoardInProgressUpdatedView, trackerBoardInReviewCreatedView,
  trackerBoardInReviewUpdatedView, trackerBoardDoneCreatedView, trackerBoardDoneUpdatedView,
  trackerBoardCanceledCreatedView, trackerBoardCanceledUpdatedView, trackerBoardOtherCreatedView,
  trackerBoardOtherUpdatedView]

/-! ## Conditions -/

def conditions : List Condition := [
  { id := "imported_assignment_member_allowed"
    meaning := "The imported assignment is clear or refers to a source member of this workspace."
    holds := .expr importedAssignmentMemberAllowed
    examples := [{ env := [], holds := true },
        { env := [("input.member", .str "member"), ("m.root", .str "workspace"),
              ("i.root", .str "workspace")]
          holds := true },
        { env := [("input.member", .str "member"), ("m.root", .str "elsewhere"),
              ("i.root", .str "workspace")]
          holds := false }] },
  { id := "seed_relation_is_related"
    meaning := "The captured edge is symmetric."
    holds := .expr (fieldIs "input.kind" "related")
    examples := [{ env := [("input.kind", .str "related")], holds := true },
        { env := [("input.kind", .str "blocks")], holds := false }]
    question := "Is the captured relation symmetric?" },
  { id := "tracker_board_canonical_status"
    meaning := "The issue has one of the workspace board's standard statuses."
    holds := .expr trackerBoardCanonicalStatus
    examples := [{ env := [("member.status", .str "backlog")], holds := true },
        { env := [("member.status", .str "waiting for feedback")], holds := false }]
    question := "Does the issue have a standard workspace board status?" }]

/-! ## Decisions -/

def decisions : List AppDecision := [
  { id := "seed_issue_relation_source_key"
    question := "How is the source of the captured relation indexed?"
    purpose := "Use one key for both orientations of a related pair and retain order for directed pairs."
    command := "tracker_seed_issue_relation"
    decides := .value "r" "source_key"
    outcomes := [
        { name := "Use the symmetric key"
          when := .cond "seed_relation_is_related"
          value := some (.min (f "s.position") (f "t.position")) }]
    otherwise := { name := "Use the directed key", value := some (f "s.position") } },
  { id := "seed_issue_relation_target_key"
    question := "How is the target of the captured relation indexed?"
    purpose := "Use one key for both orientations of a related pair and retain order for directed pairs."
    command := "tracker_seed_issue_relation"
    decides := .value "r" "target_key"
    outcomes := [
        { name := "Use the symmetric key"
          when := .cond "seed_relation_is_related"
          value := some (.max (f "s.position") (f "t.position")) }]
    otherwise := { name := "Use the directed key", value := some (f "t.position") } }]

/-! ## Labels and purposes -/

def notes : List Note := [
  label (.field "tracker_issue_properties_gate" "root") "Workspace",
  label (.field "tracker_issue_properties_gate" "ready") "Import verified",
  { subject := .field "tracker_issue_properties_gate" "sequence"
    label := "Latest assignment event sequence"
    unit := some "positions" },
  label (.field "tracker_member" "root") "Workspace",
  label (.field "tracker_member" "root_id") "Workspace identifier",
  label (.field "tracker_member" "user_id") "Source workspace member identifier",
  label (.field "tracker_member" "joined_at") "Member join time" "microseconds",
  label (.field "tracker_member" "position") "Order in the workspace" "positions",
  label (.field "tracker_issue_assignment" "root") "Workspace",
  label (.field "tracker_issue_assignment" "root_id") "Workspace identifier",
  label (.field "tracker_issue_assignment" "item") "Issue",
  label (.field "tracker_issue_assignment" "item_id") "Issue identifier",
  label (.field "tracker_issue_assignment" "member") "Assigned workspace member",
  label (.field "tracker_issue_assignment" "assignee_id") "Assigned source member identifier",
  label (.field "tracker_issue_assignment" "revision") "Assignment revision" "revisions",
  label (.field "tracker_issue_assignment" "created_at") "Assignment creation time" "microseconds",
  label (.field "tracker_issue_assignment" "updated_at") "Assignment change time" "microseconds",
  label (.field "tracker_issue_assignment_event" "root") "Workspace",
  label (.field "tracker_issue_assignment_event" "root_id") "Workspace identifier",
  label (.field "tracker_issue_assignment_event" "item") "Issue",
  label (.field "tracker_issue_assignment_event" "item_id") "Issue identifier",
  label (.field "tracker_issue_assignment_event" "assignment") "Assignment",
  label (.field "tracker_issue_assignment_event" "assignee_id") "Assigned source member identifier",
  { subject := .field "tracker_issue_assignment_event" "previous_assignee_id"
    label := "Previous source member identifier" },
  label (.field "tracker_issue_assignment_event" "revision") "Assignment revision" "revisions",
  { subject := .field "tracker_issue_assignment_event" "assignment_created_at"
    label := "Assignment creation time"
    unit := some "microseconds" },
  { subject := .field "tracker_issue_assignment_event" "updated_at"
    label := "Assignment change time"
    unit := some "microseconds" },
  label (.field "tracker_issue_assignment_event" "actor_id") "Source person making the change",
  label (.field "tracker_issue_assignment_event" "mutation_id") "Mutation identifier",
  label (.field "tracker_issue_assignment_event" "position") "Order in the workspace" "positions",
  label (.input "tracker_start_issue_properties" "root") "Workspace",
  label (.input "tracker_finish_issue_properties" "gate") "Workspace issue properties",
  label (.input "tracker_seed_member" "root") "Workspace",
  label (.input "tracker_seed_member" "gate") "Workspace issue properties",
  label (.input "tracker_seed_member" "user_id") "Source workspace member identifier",
  label (.input "tracker_seed_member" "joined_at") "Member join time" "microseconds",
  label (.input "tracker_seed_member" "position") "Order in the workspace" "positions",
  label (.input "tracker_seed_issue_assignment" "item") "Issue",
  label (.input "tracker_seed_issue_assignment" "gate") "Workspace issue properties",
  label (.input "tracker_seed_issue_assignment" "member") "Assigned workspace member",
  label (.input "tracker_seed_issue_assignment" "revision") "Assignment revision" "revisions",
  { subject := .input "tracker_seed_issue_assignment" "created_at"
    label := "Assignment creation time"
    unit := some "microseconds" },
  { subject := .input "tracker_seed_issue_assignment" "updated_at"
    label := "Assignment change time"
    unit := some "microseconds" },
  label (.input "tracker_create_issue_assignment" "item") "Issue",
  label (.input "tracker_create_issue_assignment" "member") "Assigned workspace member",
  label (.input "tracker_create_issue_assignment" "gate") "Workspace issue properties",
  { subject := .input "tracker_create_issue_assignment" "expected_revision"
    label := "Last observed assignment revision"
    unit := some "revisions" },
  label (.input "tracker_create_issue_assignment" "actor_id") "Source person making the change",
  label (.input "tracker_create_issue_assignment" "mutation_id") "Mutation identifier",
  label (.input "tracker_set_issue_assignment" "assignment") "Assignment",
  label (.input "tracker_set_issue_assignment" "member") "Assigned workspace member",
  label (.input "tracker_set_issue_assignment" "gate") "Workspace issue properties",
  { subject := .input "tracker_set_issue_assignment" "expected_revision"
    label := "Last observed assignment revision"
    unit := some "revisions" },
  label (.input "tracker_set_issue_assignment" "actor_id") "Source person making the change",
  label (.input "tracker_set_issue_assignment" "mutation_id") "Mutation identifier",
  label (.input "tracker_clear_issue_assignment" "assignment") "Assignment",
  label (.input "tracker_clear_issue_assignment" "gate") "Workspace issue properties",
  { subject := .input "tracker_clear_issue_assignment" "expected_revision"
    label := "Last observed assignment revision"
    unit := some "revisions" },
  label (.input "tracker_clear_issue_assignment" "actor_id") "Source person making the change",
  label (.input "tracker_clear_issue_assignment" "mutation_id") "Mutation identifier",
  purpose (.command "tracker_start_issue_properties") "Start restoring workspace issue properties.",
  { subject := .command "tracker_finish_issue_properties"
    purpose := "Enable live assignment after verifying the restored directory and assignments." },
  { subject := .command "tracker_seed_member"
    purpose := "Restore a person from the source workspace member directory." },
  { subject := .command "tracker_seed_issue_assignment"
    purpose := "Restore the issue assignment and its independent source revision." },
  { subject := .command "tracker_create_issue_assignment"
    purpose := "Assign an issue to a workspace member for the first time." },
  { subject := .command "tracker_set_issue_assignment"
    purpose := "Change the issue assignee if the observed assignment revision still matches." },
  { subject := .command "tracker_clear_issue_assignment"
    purpose := "Clear the assignee while retaining the assignment revision and history." },
  purpose (.view "tracker_members") "Read the imported member directory in source order.",
  { subject := .view "tracker_item_issue_assignment"
    purpose := "Read the issue's current assignment and revision." },
  { subject := .view "tracker_root_issue_assignments"
    purpose := "Read assignment records belonging to the workspace." },
  { subject := .view "tracker_issue_assignment_events"
    purpose := "Read the workspace's assignment changes in commit order." },
  { subject := .view "tracker_item_issue_assignment_events"
    purpose := "Read the issue's assignment changes in commit order." },
  label (.field "tracker_issue_relation_set" "root") "Tracker workspace",
  label (.field "tracker_issue_relation_set" "ready") "Captured relations verified",
  label (.field "tracker_issue_relation" "root") "Tracker workspace",
  label (.field "tracker_issue_relation" "source") "Source issue",
  label (.field "tracker_issue_relation" "target") "Target issue",
  label (.field "tracker_issue_relation" "kind") "Relation kind",
  label (.field "tracker_issue_relation" "source_key") "Indexed source position" "position",
  label (.field "tracker_issue_relation" "target_key") "Indexed target position" "position",
  label (.field "tracker_issue_relation" "capture_id") "Original relation identifier",
  label (.field "tracker_issue_relation" "active") "Relation is active",
  label (.field "tracker_issue_relation" "revision") "Relation revision" "revisions",
  label (.field "tracker_issue_relation" "note") "Change note",
  label (.field "tracker_issue_relation" "created_by") "Relation creator",
  label (.field "tracker_issue_relation" "created_at") "Creation time",
  label (.field "tracker_issue_relation" "updated_at") "Last change time",
  label (.input "tracker_start_issue_relations" "root") "Tracker workspace",
  label (.input "tracker_seed_issue_relation" "set") "Workspace relation set",
  label (.input "tracker_seed_issue_relation" "source") "Source issue",
  label (.input "tracker_seed_issue_relation" "target") "Target issue",
  label (.input "tracker_seed_issue_relation" "kind") "Relation kind",
  label (.input "tracker_seed_issue_relation" "capture_id") "Original relation identifier",
  label (.input "tracker_seed_issue_relation" "active") "Relation is active",
  label (.input "tracker_seed_issue_relation" "revision") "Relation revision" "revisions",
  label (.input "tracker_seed_issue_relation" "created_by") "Relation creator",
  label (.input "tracker_seed_issue_relation" "created_at") "Creation time",
  label (.input "tracker_seed_issue_relation" "updated_at") "Last change time",
  label (.input "tracker_seal_issue_relations" "set") "Workspace relation set",
  label (.input "tracker_create_issue_relation" "set") "Workspace relation set",
  label (.input "tracker_create_issue_relation" "source") "Source issue",
  label (.input "tracker_create_issue_relation" "target") "Target issue",
  label (.input "tracker_create_issue_relation" "note") "Change note",
  label (.input "tracker_remove_issue_relation" "set") "Workspace relation set",
  label (.input "tracker_remove_issue_relation" "relation") "Issue relation",
  { subject := .input "tracker_remove_issue_relation" "expected_revision"
    label := "Last seen relation revision"
    unit := some "revisions" },
  label (.input "tracker_remove_issue_relation" "note") "Change note",
  label (.input "tracker_restore_issue_relation" "set") "Workspace relation set",
  label (.input "tracker_restore_issue_relation" "relation") "Issue relation",
  { subject := .input "tracker_restore_issue_relation" "expected_revision"
    label := "Last seen relation revision"
    unit := some "revisions" },
  label (.input "tracker_restore_issue_relation" "note") "Change note",
  { subject := .command "tracker_start_issue_relations"
    purpose := "Initialize the workspace to import captured issue relations." },
  { subject := .command "tracker_seed_issue_relation"
    purpose := "Retain a captured issue relation and its original revision." },
  { subject := .command "tracker_seal_issue_relations"
    purpose := "Finish importing captured issue relations and enable related link changes." },
  { subject := .command "tracker_create_issue_relation"
    purpose := "Create a symmetric link between two active issues." },
  { subject := .command "tracker_remove_issue_relation"
    purpose := "Remove an active related link and keep its revision." },
  { subject := .command "tracker_restore_issue_relation"
    purpose := "Restore a removed related link between active issues." },
  purpose (.view "tracker_issue_relations_from") "Read issue relations by their source endpoint.",
  purpose (.view "tracker_issue_relations_to") "Read issue relations by their target endpoint.",
  purpose (.view "tracker_issue_active_blockers") "Read the active blocking links of an issue.",
  { subject := .view "tracker_all_issue_relations"
    purpose := "Read all retained relations in the tracker workspace." },
  label (.field "tracker_root" "board_backlog_count") "Active workspace issues in backlog" "issues",
  { subject := .total "tracker_root" "board_backlog_count"
    purpose := "Count active workspace issues in the backlog column." },
  label (.field "tracker_root" "board_todo_count") "Active workspace issues in todo" "issues",
  { subject := .total "tracker_root" "board_todo_count"
    purpose := "Count active workspace issues in the todo column." },
  { subject := .field "tracker_root" "board_in_progress_count"
    label := "Active workspace issues in in_progress"
    unit := some "issues" },
  { subject := .total "tracker_root" "board_in_progress_count"
    purpose := "Count active workspace issues in the in_progress column." },
  { subject := .field "tracker_root" "board_in_review_count"
    label := "Active workspace issues in in_review"
    unit := some "issues" },
  { subject := .total "tracker_root" "board_in_review_count"
    purpose := "Count active workspace issues in the in_review column." },
  label (.field "tracker_root" "board_done_count") "Active workspace issues in done" "issues",
  { subject := .total "tracker_root" "board_done_count"
    purpose := "Count active workspace issues in the done column." },
  { subject := .field "tracker_root" "board_canceled_count"
    label := "Active workspace issues in canceled"
    unit := some "issues" },
  { subject := .total "tracker_root" "board_canceled_count"
    purpose := "Count active workspace issues in the canceled column." },
  label (.field "tracker_root" "board_other_count") "Active workspace issues in other" "issues",
  { subject := .total "tracker_root" "board_other_count"
    purpose := "Count active workspace issues in the other column." },
  { subject := .view "tracker_board_backlog_created"
    purpose := "Read one workspace board column in the selected order." },
  { subject := .view "tracker_board_backlog_updated"
    purpose := "Read one workspace board column in the selected order." },
  { subject := .view "tracker_board_todo_created"
    purpose := "Read one workspace board column in the selected order." },
  { subject := .view "tracker_board_todo_updated"
    purpose := "Read one workspace board column in the selected order." },
  { subject := .view "tracker_board_in_progress_created"
    purpose := "Read one workspace board column in the selected order." },
  { subject := .view "tracker_board_in_progress_updated"
    purpose := "Read one workspace board column in the selected order." },
  { subject := .view "tracker_board_in_review_created"
    purpose := "Read one workspace board column in the selected order." },
  { subject := .view "tracker_board_in_review_updated"
    purpose := "Read one workspace board column in the selected order." },
  { subject := .view "tracker_board_done_created"
    purpose := "Read one workspace board column in the selected order." },
  { subject := .view "tracker_board_done_updated"
    purpose := "Read one workspace board column in the selected order." },
  { subject := .view "tracker_board_canceled_created"
    purpose := "Read one workspace board column in the selected order." },
  { subject := .view "tracker_board_canceled_updated"
    purpose := "Read one workspace board column in the selected order." },
  { subject := .view "tracker_board_other_created"
    purpose := "Read one workspace board column in the selected order." },
  { subject := .view "tracker_board_other_updated"
    purpose := "Read one workspace board column in the selected order." }]

/-! ## Flows -/

def flows : List Flow := [
  { id := "assign_issue_member"
    name := "Assign an issue"
    sentence := "A tracker member assigns an issue to someone in the workspace or clears its assignee."
    main := false
    starts := .actor "tracker_member"
    ends := [.field "tracker_issue_assignment" "assignee_id"] },
  { id := "seed_issue_relations"
    name := "Import issue relations"
    sentence := "A tracker owner imports captured issue links before enabling live related links."
    main := false
    starts := .actor "tracker_member"
    ends := [.field "tracker_issue_relation" "source_key",
        .field "tracker_issue_relation" "target_key"]
    decisions := ["seed_issue_relation_source_key", "seed_issue_relation_target_key"] }]

end Assignments

end Curvier
