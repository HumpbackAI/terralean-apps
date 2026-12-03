import Tracker.Notices

/-!
# Blocking relations

Creating a blocking relation only after a step-by-step check that it closes no cycle.
-/

open Memex Memex.KernelApp Memex.KernelAppStd Memex.DerivedTypes

namespace Curvier

/-! Expressions and checks that several commands share. -/

def blockerCheckUnready : Check :=
  check "blocker_check_unready" "Wait for the copied graph to finish loading." (f "g.ready")

def blockerCheckSelf : Check :=
  check "blocker_check_self" "Choose two different issues." (neg (eq (f "s.id") (f "t.id")))

def blockerRestoreInputsPaired : Expr :=
  eq (isSet (f "input.relation")) (isSet (f "input.expected_revision"))

def blockerCheckRestoreInputs : Check :=
  check "blocker_check_restore_inputs" "Supply a removed link and its revision together."
    blockerRestoreInputsPaired

def blockerSourceScope : Check :=
  check "blocker_source_scope" "Choose a source issue in this workspace."
    (eq (f "s.root") (f "g.root"))

def blockerTargetScope : Check :=
  check "blocker_target_scope" "Choose a target issue in this workspace."
    (eq (f "t.root") (f "g.root"))

def blockerSourceKind : Check :=
  check "blocker_source_kind" "Choose an issue as the source." (fieldIs "s.kind" "issue")

def blockerTargetKind : Check :=
  check "blocker_target_kind" "Choose an issue as the target." (fieldIs "t.kind" "issue")

def blockerSourceDeleted : Check :=
  check "blocker_source_deleted" "Choose a source issue outside Trash." (neg (f "s.deleted"))

def blockerTargetDeleted : Check :=
  check "blocker_target_deleted" "Choose a target issue outside Trash." (neg (f "t.deleted"))

def blockerCheckClosed : Check :=
  check "blocker_check_closed" "Start a new cycle check." (fieldIs "p.phase" "open")

def blockerCheckGraphMatches : Expr :=
  both (eq (f "p.graph_link") (f "w.blocker_graph_link"))
    (eq (f "p.graph_revision") (f "w.blocker_graph_revision"))

def blockerCheckHasGraphLink : Expr :=
  either (isSet (f "p.graph_link")) (isSet (f "w.blocker_graph_link"))

def blockerCheckCurrent : Expr := either blockerCheckGraphMatches (neg blockerCheckHasGraphLink)

def blockerCheckStale : Check :=
  check "blocker_check_stale" "The blocking graph changed. Check the current graph again."
    blockerCheckCurrent

def blockerCheckWrongVertex : Check :=
  check "blocker_check_wrong_vertex" "Use a vertex from this cycle check."
    (eq (f "v.proof") (f "p.id"))

def blockerCheckVertexClosed : Check :=
  check "blocker_check_vertex_closed" "This vertex's outgoing links are already verified."
    (neg (f "v.closed"))

def forwardBlockerCheck : Check :=
  check "blocker_check_direction" "Use the direction already chosen for this cycle check."
    (eq (f "p.reverse") (.lit (.bool false)))

def blockerCheckWrongEndpoint : Check :=
  check "blocker_check_wrong_endpoint" "Use a destination vertex in this cycle check."
    (eq (f "e.proof") (f "p.id"))

def blockerCheckWrongLinkScope : Check :=
  check "blocker_check_wrong_link_scope" "Use an outgoing link in this workspace."
    (eq (f "r.root") (f "g.root"))

def blockerCheckWrongLinkKind : Check :=
  check "blocker_check_wrong_link_kind" "Account for an active blocking link."
    (fieldIs "r.kind" "blocks")

def blockerCheckLinkInactive : Check :=
  check "blocker_check_link_inactive" "Skip removed links when checking the graph." (f "r.active")

def blockerCheckOutgoingEdgeInOrder : Expr :=
  either (neg (isSet (f "v.last_edge_key"))) (lt (f "v.last_edge_key") (f "r.target_key"))

def reverseBlockerCheck : Check :=
  check "blocker_check_direction" "Use the direction already chosen for this cycle check."
    (eq (f "p.reverse") (.lit (.bool true)))

def blockerCheckIncomingEdgeInOrder : Expr :=
  either (neg (isSet (f "v.last_edge_key"))) (lt (f "v.last_edge_key") (f "r.source_key"))

def blockerCheckIncomplete : Check :=
  check "blocker_check_incomplete" "Finish verifying the reachable blocking links."
    (eq (f "p.open_vertices") (int 0))

def linkedBlockerSourceDeleted : Check :=
  check "blocker_source_deleted" "Restore the source issue before linking it." (neg (f "s.deleted"))

def linkedBlockerTargetDeleted : Check :=
  check "blocker_target_deleted" "Restore the target issue before linking it." (neg (f "t.deleted"))

def blockerCheckRequiresRestore : Check :=
  check "blocker_check_requires_restore" "Restore the removed link selected by this cycle check."
    (neg (isSet (f "p.restore_link")))

def blockerStatusFanout : Check :=
  check "blocker_status_fanout" "This issue has reached the link limit for status updates."
    (lt (f "s.retained_outgoing_relations") (int 128))

def blockerRestoreWrongWorkspace : Check :=
  check "blocker_restore_wrong_workspace" "Choose a blocking link in this workspace."
    (eq (f "r.root") (f "g.root"))

def blockerRestoreKind : Check :=
  check "blocker_restore_kind" "Choose a blocking link to restore." (fieldIs "r.kind" "blocks")

def blockerRestoreActive : Check :=
  check "blocker_restore_active" "Choose a removed blocking link." (neg (f "r.active"))

def blockerRestoreRevision : Check :=
  check "blocker_restore_revision" "Reload the link before restoring it."
    (eq (f "r.revision") (f "p.restore_revision"))

def blockerRestoreSource : Check :=
  check "blocker_restore_source" "Use the link's source in this cycle check."
    (eq (f "r.source") (f "s.id"))

def blockerRestoreTarget : Check :=
  check "blocker_restore_target" "Use the link's target in this cycle check."
    (eq (f "r.target") (f "t.id"))

namespace Blockers

/-! ## Record types -/

def trackerBlockerCheck : RecordType where
  id := "tracker_blocker_check"
  fields := [ref "graph" "tracker_issue_relation_set", ref "source" "tracker_item",
    ref "target" "tracker_item", fld "graph_link" .uuid, fld "graph_revision" .int,
    ref "excluded" "tracker_item", fld "reverse" .bool true,
    ref "restore_link" "tracker_issue_relation" false, fld "restore_revision" .int,
    fld "request" .str true, fld "open_vertices" .int true,
    choice "phase" ["open", "accepted", "declined"]]

def trackerBlockerCheckVertex : RecordType where
  id := "tracker_blocker_check_vertex"
  fields := [ref "proof" "tracker_blocker_check", ref "issue" "tracker_item",
    fld "accounted_edges" .int true, fld "last_edge_key" .int, fld "closed" .bool true]
  uniques := [["proof", "issue"]]

def types : List RecordType := [trackerBlockerCheck, trackerBlockerCheckVertex]

/-! ## Counts -/

def rollups : List RelationRollup := [
  rollup "tracker_item_active_outgoing_blockers" "tracker_item" "active_outgoing_blockers"
    "tracker_issue_relation" "source" .count
    (filter := some (both (fieldIs "kind" "blocks") (f "active"))),
  rollup "tracker_item_active_incoming_blockers" "tracker_item" "active_incoming_blockers"
    "tracker_issue_relation" "target" .count
    (filter := some (both (fieldIs "kind" "blocks") (f "active"))),
  rollup "tracker_item_retained_outgoing_relations" "tracker_item" "retained_outgoing_relations"
    "tracker_issue_relation" "source" .count]

/-! ## Follow-on writes -/

def followOns : List FollowOn := [
  { id := "tracker_advance_blocker_graph"
    typeID := "tracker_issue_relation"
    generation := 1
    condition := both (fieldIs "kind" "blocks") (fieldIsNot "__derive_event" "delete")
    actions := [
        { id := "advance_blocker_graph"
          kind := .update
          typeID := "tracker_root"
          generation := 1
          fields := [{ fieldID := "blocker_graph_link", expression := f "__derive_record" },
              { fieldID := "blocker_graph_revision", expression := f "revision" }]
          targetField := some "root" }] }]

/-! ## Commands -/

def trackerBeginBlockerCheck : Command where
  name := "tracker_begin_blocker_check"
  roles := ["owner"]
  params := [refParam "graph" "tracker_issue_relation_set", refParam "source" "tracker_item",
    refParam "target" "tracker_item", param "request" .str,
    refParam "relation" "tracker_issue_relation" false, param "expected_revision" .int false]
  bindings := [bindInput "g" "tracker_issue_relation_set" "graph",
    bindField "w" "tracker_root" "g" "root", bindInput "s" "tracker_item" "source",
    bindInput "t" "tracker_item" "target"]
  checks := [blockerCheckUnready, blockerCheckSelf, blockerCheckRestoreInputs, blockerSourceScope,
    blockerTargetScope, blockerSourceKind, blockerTargetKind, blockerSourceDeleted,
    blockerTargetDeleted]
  effects := [
    .create "p" "tracker_blocker_check" [("graph", f "g.id"), ("source", f "s.id"),
      ("target", f "t.id"), ("excluded", f "s.id"), ("reverse", .lit (.bool false)),
      ("graph_link", f "w.blocker_graph_link"), ("graph_revision", f "w.blocker_graph_revision"),
      ("request", f "input.request"), ("restore_link", f "input.relation"),
      ("restore_revision", f "input.expected_revision"), ("phase", str "open"),
      ("open_vertices", int 1)],
    .create "vertex" "tracker_blocker_check_vertex" [("proof", f "p.id"), ("issue", f "t.id"),
      ("accounted_edges", int 0), ("closed", .lit (.bool false))]]

def trackerBeginBlockerCheckReverse : Command where
  name := "tracker_begin_blocker_check_reverse"
  roles := ["owner"]
  params := [refParam "graph" "tracker_issue_relation_set", refParam "source" "tracker_item",
    refParam "target" "tracker_item", param "request" .str,
    refParam "relation" "tracker_issue_relation" false, param "expected_revision" .int false]
  bindings := [bindInput "g" "tracker_issue_relation_set" "graph",
    bindField "w" "tracker_root" "g" "root", bindInput "s" "tracker_item" "source",
    bindInput "t" "tracker_item" "target"]
  checks := [blockerCheckUnready, blockerCheckSelf, blockerCheckRestoreInputs, blockerSourceScope,
    blockerTargetScope, blockerSourceKind, blockerTargetKind, blockerSourceDeleted,
    blockerTargetDeleted]
  effects := [
    .create "p" "tracker_blocker_check" [("graph", f "g.id"), ("source", f "s.id"),
      ("target", f "t.id"), ("excluded", f "t.id"), ("reverse", .lit (.bool true)),
      ("graph_link", f "w.blocker_graph_link"), ("graph_revision", f "w.blocker_graph_revision"),
      ("request", f "input.request"), ("restore_link", f "input.relation"),
      ("restore_revision", f "input.expected_revision"), ("phase", str "open"),
      ("open_vertices", int 1)],
    .create "vertex" "tracker_blocker_check_vertex" [("proof", f "p.id"), ("issue", f "s.id"),
      ("accounted_edges", int 0), ("closed", .lit (.bool false))]]

def trackerAddBlockerCheckVertex : Command where
  name := "tracker_add_blocker_check_vertex"
  roles := ["owner"]
  params := [refParam "proof" "tracker_blocker_check", refParam "issue" "tracker_item"]
  bindings := [bindInput "p" "tracker_blocker_check" "proof",
    bindField "g" "tracker_issue_relation_set" "p" "graph", bindField "w" "tracker_root" "g" "root",
    bindInput "i" "tracker_item" "issue"]
  checks := [blockerCheckClosed, blockerCheckStale,
    check "blocker_check_cycle" "This link would make the issues block each other in a cycle."
      (neg (eq (f "i.id") (f "p.excluded"))),
    check "blocker_check_vertex_scope" "Use an issue in the same workspace."
      (eq (f "i.root") (f "g.root")),
    check "blocker_check_vertex_kind" "Use an issue from the blocking graph."
      (fieldIs "i.kind" "issue")]
  effects := [
    .create "vertex" "tracker_blocker_check_vertex" [("proof", f "p.id"), ("issue", f "i.id"),
      ("accounted_edges", int 0), ("closed", .lit (.bool false))],
    .update "p" [("open_vertices", plus "p.open_vertices" (int 1))]]

def trackerAccountBlockerCheckEdge : Command where
  name := "tracker_account_blocker_check_edge"
  roles := ["owner"]
  params := [refParam "proof" "tracker_blocker_check",
    refParam "vertex" "tracker_blocker_check_vertex",
    refParam "endpoint" "tracker_blocker_check_vertex", refParam "link" "tracker_issue_relation"]
  bindings := [bindInput "p" "tracker_blocker_check" "proof",
    bindField "g" "tracker_issue_relation_set" "p" "graph", bindField "w" "tracker_root" "g" "root",
    bindInput "v" "tracker_blocker_check_vertex" "vertex",
    bindInput "e" "tracker_blocker_check_vertex" "endpoint",
    bindInput "r" "tracker_issue_relation" "link"]
  checks := [blockerCheckClosed, blockerCheckStale, blockerCheckWrongVertex,
    blockerCheckVertexClosed, forwardBlockerCheck, blockerCheckWrongEndpoint,
    blockerCheckWrongLinkScope, blockerCheckWrongLinkKind, blockerCheckLinkInactive,
    check "blocker_check_wrong_link_source" "Use a link from the current vertex."
      (eq (f "r.source") (f "v.issue")),
    check "blocker_check_wrong_link_target" "Use the vertex for this link's destination."
      (eq (f "r.target") (f "e.issue")),
    check "blocker_check_edge_order" "Account for links once, in adjacent issue order."
      blockerCheckOutgoingEdgeInOrder]
  effects := [
    .update "v" [("accounted_edges", plus "v.accounted_edges" (int 1)),
      ("last_edge_key", f "r.target_key")]]

def trackerAccountBlockerCheckEdgeReverse : Command where
  name := "tracker_account_blocker_check_edge_reverse"
  roles := ["owner"]
  params := [refParam "proof" "tracker_blocker_check",
    refParam "vertex" "tracker_blocker_check_vertex",
    refParam "endpoint" "tracker_blocker_check_vertex", refParam "link" "tracker_issue_relation"]
  bindings := [bindInput "p" "tracker_blocker_check" "proof",
    bindField "g" "tracker_issue_relation_set" "p" "graph", bindField "w" "tracker_root" "g" "root",
    bindInput "v" "tracker_blocker_check_vertex" "vertex",
    bindInput "e" "tracker_blocker_check_vertex" "endpoint",
    bindInput "r" "tracker_issue_relation" "link"]
  checks := [blockerCheckClosed, blockerCheckStale, blockerCheckWrongVertex,
    blockerCheckVertexClosed, reverseBlockerCheck, blockerCheckWrongEndpoint,
    blockerCheckWrongLinkScope, blockerCheckWrongLinkKind, blockerCheckLinkInactive,
    check "blocker_check_wrong_link_source" "Use a link from the current vertex."
      (eq (f "r.target") (f "v.issue")),
    check "blocker_check_wrong_link_target" "Use the vertex for this link's destination."
      (eq (f "r.source") (f "e.issue")),
    check "blocker_check_edge_order" "Account for links once, in adjacent issue order."
      blockerCheckIncomingEdgeInOrder]
  effects := [
    .update "v" [("accounted_edges", plus "v.accounted_edges" (int 1)),
      ("last_edge_key", f "r.source_key")]]

def trackerCloseBlockerCheckVertex : Command where
  name := "tracker_close_blocker_check_vertex"
  roles := ["owner"]
  params := [refParam "proof" "tracker_blocker_check",
    refParam "vertex" "tracker_blocker_check_vertex"]
  bindings := [bindInput "p" "tracker_blocker_check" "proof",
    bindField "g" "tracker_issue_relation_set" "p" "graph", bindField "w" "tracker_root" "g" "root",
    bindInput "v" "tracker_blocker_check_vertex" "vertex", bindField "i" "tracker_item" "v" "issue"]
  checks := [blockerCheckClosed, blockerCheckStale, blockerCheckWrongVertex,
    blockerCheckVertexClosed, forwardBlockerCheck,
    check "blocker_check_incomplete_vertex"
      "Account for all active links in the selected direction first."
      (eq (f "v.accounted_edges") (f "i.active_outgoing_blockers"))]
  effects := [.update "v" [("closed", .lit (.bool true))],
    .update "p" [("open_vertices", .sub (f "p.open_vertices") (int 1))]]

def trackerCloseBlockerCheckVertexReverse : Command where
  name := "tracker_close_blocker_check_vertex_reverse"
  roles := ["owner"]
  params := [refParam "proof" "tracker_blocker_check",
    refParam "vertex" "tracker_blocker_check_vertex"]
  bindings := [bindInput "p" "tracker_blocker_check" "proof",
    bindField "g" "tracker_issue_relation_set" "p" "graph", bindField "w" "tracker_root" "g" "root",
    bindInput "v" "tracker_blocker_check_vertex" "vertex", bindField "i" "tracker_item" "v" "issue"]
  checks := [blockerCheckClosed, blockerCheckStale, blockerCheckWrongVertex,
    blockerCheckVertexClosed, reverseBlockerCheck,
    check "blocker_check_incomplete_vertex"
      "Account for all active links in the selected direction first."
      (eq (f "v.accounted_edges") (f "i.active_incoming_blockers"))]
  effects := [.update "v" [("closed", .lit (.bool true))],
    .update "p" [("open_vertices", .sub (f "p.open_vertices") (int 1))]]

def trackerDeclineBlockerCheck : Command where
  name := "tracker_decline_blocker_check"
  roles := ["owner"]
  params := [refParam "proof" "tracker_blocker_check"]
  bindings := [bindInput "p" "tracker_blocker_check" "proof",
    bindField "g" "tracker_issue_relation_set" "p" "graph", bindField "w" "tracker_root" "g" "root"]
  checks := [blockerCheckClosed]
  effects := [.update "p" [("phase", str "declined")]]

def trackerCreateCheckedBlocker : Command where
  name := "tracker_create_checked_blocker"
  roles := ["owner"]
  params := [refParam "proof" "tracker_blocker_check"]
  bindings := [bindInput "p" "tracker_blocker_check" "proof",
    bindField "g" "tracker_issue_relation_set" "p" "graph", bindField "w" "tracker_root" "g" "root",
    bindField "s" "tracker_item" "p" "source", bindField "t" "tracker_item" "p" "target"]
  checks := [blockerCheckClosed, blockerCheckStale, blockerCheckIncomplete,
    linkedBlockerSourceDeleted, linkedBlockerTargetDeleted, blockerCheckRequiresRestore,
    blockerStatusFanout]
  effects := [
    .create "r" "tracker_issue_relation" [("active", .lit (.bool true)), ("updated_at", f "now"),
      ("root", f "g.root"), ("source", f "s.id"), ("target", f "t.id"), ("kind", str "blocks"),
      ("source_key", f "s.position"), ("target_key", f "t.position"), ("revision", int 1),
      ("created_by", f "actor"), ("created_at", f "now")],
    .update "p" [("phase", str "accepted")]]

def trackerCreateCheckedBlockerWithNote : Command where
  name := "tracker_create_checked_blocker_with_note"
  roles := ["owner"]
  params := [refParam "proof" "tracker_blocker_check", param "note" .text]
  bindings := [bindInput "p" "tracker_blocker_check" "proof",
    bindField "g" "tracker_issue_relation_set" "p" "graph", bindField "w" "tracker_root" "g" "root",
    bindField "s" "tracker_item" "p" "source", bindField "t" "tracker_item" "p" "target"]
  checks := [blockerCheckClosed, blockerCheckStale, blockerCheckIncomplete,
    linkedBlockerSourceDeleted, linkedBlockerTargetDeleted, blockerCheckRequiresRestore,
    blockerStatusFanout]
  effects := [
    .create "change_note" "tracker_relation_change_note" [("root", f "g.root"),
      ("body", f "input.note")],
    .create "r" "tracker_issue_relation" [("active", .lit (.bool true)), ("updated_at", f "now"),
      ("change_note", f "change_note.id"), ("root", f "g.root"), ("source", f "s.id"),
      ("target", f "t.id"), ("kind", str "blocks"), ("source_key", f "s.position"),
      ("target_key", f "t.position"), ("revision", int 1), ("created_by", f "actor"),
      ("created_at", f "now")],
    .update "p" [("phase", str "accepted")]]

def trackerRestoreCheckedBlocker : Command where
  name := "tracker_restore_checked_blocker"
  roles := ["owner"]
  params := [refParam "proof" "tracker_blocker_check"]
  bindings := [bindInput "p" "tracker_blocker_check" "proof",
    bindField "g" "tracker_issue_relation_set" "p" "graph", bindField "w" "tracker_root" "g" "root",
    bindField "s" "tracker_item" "p" "source", bindField "t" "tracker_item" "p" "target",
    bindField "r" "tracker_issue_relation" "p" "restore_link"]
  checks := [blockerCheckClosed, blockerCheckStale, blockerCheckIncomplete,
    linkedBlockerSourceDeleted, linkedBlockerTargetDeleted, blockerRestoreWrongWorkspace,
    blockerRestoreKind, blockerRestoreActive, blockerRestoreRevision, blockerRestoreSource,
    blockerRestoreTarget]
  effects := [
    .update "r" [("active", .lit (.bool true)), ("updated_at", f "now"),
      ("revision", plus "r.revision" (int 1))],
    .update "p" [("phase", str "accepted")]]

def trackerRestoreCheckedBlockerWithNote : Command where
  name := "tracker_restore_checked_blocker_with_note"
  roles := ["owner"]
  params := [refParam "proof" "tracker_blocker_check", param "note" .text]
  bindings := [bindInput "p" "tracker_blocker_check" "proof",
    bindField "g" "tracker_issue_relation_set" "p" "graph", bindField "w" "tracker_root" "g" "root",
    bindField "s" "tracker_item" "p" "source", bindField "t" "tracker_item" "p" "target",
    bindField "r" "tracker_issue_relation" "p" "restore_link"]
  checks := [blockerCheckClosed, blockerCheckStale, blockerCheckIncomplete,
    linkedBlockerSourceDeleted, linkedBlockerTargetDeleted, blockerRestoreWrongWorkspace,
    blockerRestoreKind, blockerRestoreActive, blockerRestoreRevision, blockerRestoreSource,
    blockerRestoreTarget]
  effects := [
    .create "change_note" "tracker_relation_change_note" [("root", f "g.root"),
      ("body", f "input.note")],
    .update "r" [("active", .lit (.bool true)), ("updated_at", f "now"),
      ("change_note", f "change_note.id"), ("revision", plus "r.revision" (int 1))],
    .update "p" [("phase", str "accepted")]]

def commands : List Command := [
  trackerBeginBlockerCheck, trackerBeginBlockerCheckReverse, trackerAddBlockerCheckVertex,
  trackerAccountBlockerCheckEdge, trackerAccountBlockerCheckEdgeReverse,
  trackerCloseBlockerCheckVertex, trackerCloseBlockerCheckVertexReverse,
  trackerDeclineBlockerCheck, trackerCreateCheckedBlocker, trackerCreateCheckedBlockerWithNote,
  trackerRestoreCheckedBlocker, trackerRestoreCheckedBlockerWithNote]

/-! ## Views -/

def trackerBlockerCheckVerticesView : View where
  name := "tracker_blocker_check_vertices"
  root := "tracker_blocker_check"
  member := "tracker_blocker_check_vertex"
  relation := "proof"
  reason := str "cycle check vertex"

def trackerActiveOutgoingBlockersView : View where
  name := "tracker_active_outgoing_blockers"
  root := "tracker_item"
  member := "tracker_issue_relation"
  relation := "source"
  select := both (fieldIs "member.kind" "blocks") (f "member.active")
  reason := str "blocking link"
  sort := [{ field := "target_key" }]

def trackerActiveIncomingBlockersView : View where
  name := "tracker_active_incoming_blockers"
  root := "tracker_item"
  member := "tracker_issue_relation"
  relation := "target"
  select := both (fieldIs "member.kind" "blocks") (f "member.active")
  reason := str "blocking link"
  sort := [{ field := "source_key" }]

def trackerActiveBlockingGraphView : View where
  name := "tracker_active_blocking_graph"
  root := "tracker_root"
  member := "tracker_issue_relation"
  relation := "root"
  select := both (fieldIs "member.kind" "blocks") (f "member.active")
  reason := str "active blocking link"
  sort := [{ field := "source_key" }, { field := "target_key" }]

def views : List View := [
  trackerBlockerCheckVerticesView, trackerActiveOutgoingBlockersView,
  trackerActiveIncomingBlockersView, trackerActiveBlockingGraphView]

/-! ## Conditions -/

def conditions : List Condition := [
  { id := "blocker_check_has_graph_link"
    meaning := "At least one side records a previous change to the graph."
    holds := .expr blockerCheckHasGraphLink
    examples := [{ env := [("p.graph_link", .str "link")], holds := true },
        { env := [], holds := false }]
    question := "Does the check or the graph have a previous change?" },
  { id := "blocker_check_graph_matches"
    meaning := "Both sides record the same changed link and the same revision of that link."
    holds := .expr blockerCheckGraphMatches
    examples := [
        { env := [("p.graph_link", .str "link"), ("w.blocker_graph_link", .str "link"),
              ("p.graph_revision", .int 2), ("w.blocker_graph_revision", .int 2)]
          holds := true },
        { env := [("p.graph_link", .str "link"), ("w.blocker_graph_link", .str "link"),
              ("p.graph_revision", .int 2), ("w.blocker_graph_revision", .int 3)]
          holds := false }]
    question := "Do both sides name the same graph change?" },
  { id := "blocker_check_current"
    meaning := "The blocking graph has stayed unchanged since verification began."
    holds := .expr blockerCheckCurrent
    examples := [{ env := [], holds := true },
        { env := [("w.blocker_graph_link", .str "new")], holds := false }]
    question := "Does this certificate still describe the current graph?" },
  { id := "blocker_restore_inputs_paired"
    meaning := "A restored link has both an identifier and a revision."
    holds := .expr blockerRestoreInputsPaired
    examples := [{ env := [], holds := true },
        { env := [("input.relation", .str "link")], holds := false }]
    question := "Are the removed link and its revision both supplied or both absent?" },
  { id := "blocker_check_outgoing_edge_in_order"
    meaning := "The next edge has a greater destination key, or this is the first edge."
    holds := .expr blockerCheckOutgoingEdgeInOrder
    examples := [{ env := [("r.target_key", .int 4)], holds := true },
        { env := [("v.last_edge_key", .int 4), ("r.target_key", .int 4)], holds := false }]
    question := "Can this distinct link be counted next?" },
  { id := "blocker_check_incoming_edge_in_order"
    meaning := "The next incoming edge has a greater source key, or this is the first edge."
    holds := .expr blockerCheckIncomingEdgeInOrder
    examples := [{ env := [("r.source_key", .int 4)], holds := true },
        { env := [("v.last_edge_key", .int 4), ("r.source_key", .int 4)], holds := false }]
    question := "Can this distinct incoming link be counted next?" }]

/-! ## Labels and purposes -/

def notes : List Note := [
  label (.field "tracker_item" "active_outgoing_blockers") "Active outgoing blockers" "links",
  { subject := .total "tracker_item" "active_outgoing_blockers"
    purpose := "Count all active outgoing blocking links, including links on issues in Trash." },
  label (.field "tracker_item" "active_incoming_blockers") "Active incoming blockers" "links",
  { subject := .total "tracker_item" "active_incoming_blockers"
    purpose := "Count all active incoming blocking links, including links on issues in Trash." },
  label (.field "tracker_item" "retained_outgoing_relations") "Retained outgoing relations" "links",
  { subject := .total "tracker_item" "retained_outgoing_relations"
    purpose := "Keep enough capacity for the blocker status rollup after creating a link." },
  label (.field "tracker_root" "blocker_graph_link") "Most recently changed blocking link",
  { subject := .field "tracker_root" "blocker_graph_revision"
    label := "Revision of the most recently changed blocking link"
    unit := some "revisions" },
  purpose (.view "tracker_blocker_check_vertices") "Resume verification of a cycle check.",
  { subject := .view "tracker_active_outgoing_blockers"
    purpose := "Read every active outgoing blocking link ordered by its destination key." },
  { subject := .view "tracker_active_incoming_blockers"
    purpose := "Read every active incoming blocking link ordered by its source key." },
  { subject := .view "tracker_active_blocking_graph"
    purpose := "Read the workspace blocking graph when verifying many reachable issues." },
  label (.field "tracker_blocker_check" "graph") "Workspace graph",
  label (.field "tracker_blocker_check" "source") "Source issue of the proposed link",
  label (.field "tracker_blocker_check" "target") "Target issue of the proposed link",
  { subject := .field "tracker_blocker_check" "graph_link"
    label := "Last changed blocking link when the check started" },
  { subject := .field "tracker_blocker_check" "graph_revision"
    label := "Revision of the last changed link when the check started"
    unit := some "revisions" },
  label (.field "tracker_blocker_check" "excluded") "Endpoint excluded from the cycle check",
  label (.field "tracker_blocker_check" "reverse") "Check incoming links",
  label (.field "tracker_blocker_check" "restore_link") "Removed blocking link to restore",
  { subject := .field "tracker_blocker_check" "restore_revision"
    label := "Last known revision of the removed link"
    unit := some "revisions" },
  label (.field "tracker_blocker_check" "request") "Exact checked link request",
  { subject := .field "tracker_blocker_check" "open_vertices"
    label := "Issues with links still to verify"
    unit := some "issues" },
  label (.field "tracker_blocker_check" "phase") "Cycle check phase",
  label (.field "tracker_blocker_check_vertex" "proof") "Cycle check owning this vertex",
  label (.field "tracker_blocker_check_vertex" "issue") "Issue in the verified set",
  { subject := .field "tracker_blocker_check_vertex" "accounted_edges"
    label := "Links already accounted for"
    unit := some "links" },
  { subject := .field "tracker_blocker_check_vertex" "last_edge_key"
    label := "Adjacent issue order of the last accounted link"
    unit := some "positions" },
  { subject := .field "tracker_blocker_check_vertex" "closed"
    label := "All links in the selected direction have been verified" },
  { subject := .command "tracker_begin_blocker_check"
    purpose := "Start checking outgoing links from the target issue." },
  label (.input "tracker_begin_blocker_check" "graph") "Workspace graph",
  label (.input "tracker_begin_blocker_check" "source") "Blocking issue",
  label (.input "tracker_begin_blocker_check" "target") "Blocked issue",
  label (.input "tracker_begin_blocker_check" "request") "Exact checked link request",
  label (.input "tracker_begin_blocker_check" "relation") "Removed blocking link to restore",
  { subject := .input "tracker_begin_blocker_check" "expected_revision"
    label := "Last known link revision"
    unit := some "revisions" },
  { subject := .command "tracker_begin_blocker_check_reverse"
    purpose := "Start checking incoming links to the source issue." },
  label (.input "tracker_begin_blocker_check_reverse" "graph") "Workspace graph",
  label (.input "tracker_begin_blocker_check_reverse" "source") "Blocking issue",
  label (.input "tracker_begin_blocker_check_reverse" "target") "Blocked issue",
  label (.input "tracker_begin_blocker_check_reverse" "request") "Exact checked link request",
  label (.input "tracker_begin_blocker_check_reverse" "relation") "Removed blocking link to restore",
  { subject := .input "tracker_begin_blocker_check_reverse" "expected_revision"
    label := "Last known link revision"
    unit := some "revisions" },
  { subject := .command "tracker_add_blocker_check_vertex"
    purpose := "Include a reachable issue other than the excluded endpoint." },
  label (.input "tracker_add_blocker_check_vertex" "proof") "Current cycle check",
  label (.input "tracker_add_blocker_check_vertex" "issue") "Issue to add to the verified set",
  { subject := .command "tracker_account_blocker_check_edge"
    purpose := "Account for an outgoing link in a forward check." },
  label (.input "tracker_account_blocker_check_edge" "proof") "Current cycle check",
  { subject := .input "tracker_account_blocker_check_edge" "vertex"
    label := "Issue whose links are being verified" },
  { subject := .input "tracker_account_blocker_check_edge" "endpoint"
    label := "Vertex at the other end of the counted link" },
  { subject := .input "tracker_account_blocker_check_edge" "link"
    label := "Blocking link in the selected direction" },
  { subject := .command "tracker_account_blocker_check_edge_reverse"
    purpose := "Account for an incoming link in a reverse check." },
  label (.input "tracker_account_blocker_check_edge_reverse" "proof") "Current cycle check",
  { subject := .input "tracker_account_blocker_check_edge_reverse" "vertex"
    label := "Issue whose links are being verified" },
  { subject := .input "tracker_account_blocker_check_edge_reverse" "endpoint"
    label := "Vertex at the other end of the counted link" },
  { subject := .input "tracker_account_blocker_check_edge_reverse" "link"
    label := "Blocking link in the selected direction" },
  { subject := .command "tracker_close_blocker_check_vertex"
    purpose := "Complete this vertex after verifying all outgoing links." },
  label (.input "tracker_close_blocker_check_vertex" "proof") "Current cycle check",
  { subject := .input "tracker_close_blocker_check_vertex" "vertex"
    label := "Issue whose links are being verified" },
  { subject := .command "tracker_close_blocker_check_vertex_reverse"
    purpose := "Complete this vertex after verifying all incoming links." },
  label (.input "tracker_close_blocker_check_vertex_reverse" "proof") "Current cycle check",
  { subject := .input "tracker_close_blocker_check_vertex_reverse" "vertex"
    label := "Issue whose links are being verified" },
  purpose (.command "tracker_decline_blocker_check") "Close an unused or stale cycle check.",
  label (.input "tracker_decline_blocker_check" "proof") "Current cycle check",
  { subject := .command "tracker_create_checked_blocker"
    purpose := "Create a blocking link after proving there is no cycle." },
  label (.input "tracker_create_checked_blocker" "proof") "Current cycle check",
  { subject := .command "tracker_create_checked_blocker_with_note"
    purpose := "Create a checked blocking link and retain its note." },
  label (.input "tracker_create_checked_blocker_with_note" "proof") "Current cycle check",
  label (.input "tracker_create_checked_blocker_with_note" "note") "Note on the relation history",
  { subject := .command "tracker_restore_checked_blocker"
    purpose := "Restore a removed blocking link after proving there is no cycle." },
  label (.input "tracker_restore_checked_blocker" "proof") "Current cycle check",
  { subject := .command "tracker_restore_checked_blocker_with_note"
    purpose := "Restore a checked blocking link and retain its note." },
  label (.input "tracker_restore_checked_blocker_with_note" "proof") "Current cycle check",
  label (.input "tracker_restore_checked_blocker_with_note" "note") "Note on the relation history"]

end Blockers

end Curvier
