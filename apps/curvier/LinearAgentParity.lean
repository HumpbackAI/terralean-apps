import LinearTeamKeyHistory

/-!
# Agent tool parity for the kernel Linear tracker

The installed Linear program (stored v74, `LinearTeamKeyHistory`) plus the agent
operations our old planning tracker gave agents and the first agent upgrade left out:

* `agent_create_team_item` / `agent_create_team_child_item`: a numbered team issue with
  worker and model attribution, its metadata, an optional external key and work id, an
  initial workflow state, and (child form) a project or milestone parent.
* `agent_link_parent_session`: mark a claim (made with `agent_claim_item` in the same
  batch) as taken for a subagent under the caller's own live session.
* `agent_move_team_item` / `agent_set_item_status`: claim-checked status changes other
  than Done (Done stays with `agent_finish_*`, which needs new evidence).
* `agent_set_item_metadata`: the item's own metadata, written under the caller's claim.
  The caller merges keys into the JSON it read and sends `expected_revisions`.
* `agent_bind_item_team`: give a teamless issue a team, number and workflow state.
* `agent_add_blocker` / `agent_add_created_item_blocker` / `agent_remove_blocker` /
  `agent_restore_blocker`: `blocks` links the claim holder (or the item's creating
  agent) may edit. A new link must keep the blocking graph acyclic by a local rule: the
  blocked issue blocks nothing yet, or the blocker is blocked by nothing.
* `agent_end_claim_with_outcome`: end a claim as completed, released or failed.
* `tracker_agent_feed`: comments and status changes on each issue, with the issue's
  creating agent, claiming agent, creator and assignee copied onto each row, so one
  typed query finds the activity on "my" issues after a cursor.
-/

open Memex Memex.KernelApp Memex.KernelAppStd Memex.DerivedTypes

namespace LinearPreview.AgentParity

def itemT : String := "tracker_item"
def sessionT : String := "tracker_agent_session"
def activityT : String := "tracker_agent_activity"
def feedT : String := "tracker_agent_feed"
def stateT : String := "tracker_state"
def teamT : String := "tracker_team"
def rootT : String := "tracker_root"
def relationT : String := "tracker_issue_relation"
def relationSetT : String := "tracker_issue_relation_set"

/-! ## Schema -/

def itemFields : List Field :=
  [fld "work_id" .str, fld "created_by_worker" .str, fld "created_by_model" .str,
   ref "feed_comment" "tracker_comment" false, fld "feed_comment_author" .uuid,
   fld "feed_comment_at" .timestamp]

def feed : RecordType where
  id := feedT
  fields := [ref "root" rootT, ref "item" itemT, fld "kind" .str true,
    ref "comment" "tracker_comment" false, fld "actor_id" .uuid,
    fld "status" .str, fld "previous_status" .str, fld "state" .uuid, fld "previous_state" .uuid,
    fld "created_by_worker" .str, fld "claim_worker" .str, fld "creator_id" .uuid,
    fld "assignee_id" .uuid, fld "occurred_at" .timestamp]
  queryable := ["root", "item", "kind", "created_by_worker", "claim_worker", "creator_id",
    "assignee_id", "occurred_at"]

def extendType (t : RecordType) : RecordType :=
  if t.id == itemT then
    { t with fields := t.fields ++ itemFields
             queryable := t.queryable ++ ["work_id", "created_by_worker"] }
  else if t.id == sessionT then
    { t with fields := t.fields ++ [ref "parent_session" sessionT false]
             queryable := t.queryable ++ ["parent_session"] }
  else t

/-! ## Shared pieces -/

def identity : List Param := paramsOf .str ["worker", "model"]
def sessionParam : Param := refParam "session" sessionT
def sessionBindings : List Binding :=
  [bindInput "c" sessionT "session", bindField "i" itemT "c" "item"]

def audit (action : Expr) (session : Expr := .lit .none) (note : Expr := .lit .none) : KernelApp.Effect :=
  .create "a" activityT [
    ("root", f "i.root"), ("item", f "i.id"), ("actor_id", f "actor"),
    ("worker", f "input.worker"), ("model", f "input.model"), ("action", action),
    ("occurred_at", f "now"), ("session", session), ("note", note)]

def renew : KernelApp.Effect :=
  .update "c" [("lease_until", .add (f "now") (.mul (f "c.lease_seconds") (int 1000000)))]

def liveItem : Check := check "item_deleted" "Choose an item that has not been deleted." (neg (f "i.deleted"))
def issueOnly : Check := check "issue_required" "Choose an issue." (fieldIs "i.kind" "issue")
def currentClaim : Check :=
  check "not_current_claim" "Read the current agent_session on the issue." (eq (f "i.agent_session") (f "c.id"))
def holderHolds : Expr :=
  both (fieldIs "c.state" "active") (both (eq (f "c.holder") (f "actor")) (eq (f "c.worker") (f "input.worker")))
def holder : Check :=
  check "not_holder" "Only the worker holding this active claim or lock may do this." holderHolds
def stillLive : Check :=
  check "lease_expired" "Claim the issue again. This lease has expired." (lt (f "now") (f "c.lease_until"))
def claimChecks : List Check := [liveItem, currentClaim, holder, stillLive]

def titleCheck : Check := check "empty_title" "Enter an issue title." (neg (fieldIs "input.title" ""))
def priorityRange : Expr :=
  both (neg (lt (f "input.priority") (int 0))) (neg (lt (int 4) (f "input.priority")))
def priorityCheck : Check :=
  check "invalid_priority" "Choose an issue priority from zero through four." priorityRange
def ordinaryState : Expr := both (f "s.active") (neg (f "s.system"))
def stateAvailable : Check :=
  check "unavailable_state" "Choose an active, ordinary workflow state." ordinaryState
def notDoneState : Check :=
  check "done_state_needs_evidence"
    "Choose a state that is not completed; finish with agent_finish_team_item and new evidence."
    (neg (fieldIs "s.category" "completed"))
def archiveDestination : Expr :=
  either (neg (isSet (f "s.archive_pending"))) (eq (f "i.state") (f "s.id"))
def archiveCheck : Check :=
  check "workflow_state_archiving" "Choose another destination while this state is being archived."
    archiveDestination

/-! ## Create -/

def createInputs : List Param :=
  [refParam "root" rootT, refParam "state" stateT] ++ identity ++
  [param "title" .str, param "description" .markdown, param "priority" .int,
   param "metadata" .text, param "external_key" .str false, param "work_id" .str false]

def createChecks : List Check :=
  [titleCheck, priorityCheck, stateAvailable, notDoneState,
   check "wrong_tracker_root" "That team belongs to another tracker." (eq (f "t.root") (f "r.id")),
   check "deleted_team" "That team has been deleted." (neg (f "t.deleted")),
   check "issue_numbers_exhausted" "That team has no more issue numbers."
     (lt (f "t.next_number") (int 2147483647)),
   check "empty_external_key" "Leave external_key out or give it text." (neg (fieldIs "input.external_key" "")),
   check "empty_work_id" "Leave work_id out or give it text." (neg (fieldIs "input.work_id" ""))]

def createdItem (child : Bool) : List (String × Expr) :=
  [("root", f "r.id"), ("kind", str "issue"), ("title", f "input.title"),
   ("description", f "input.description"), ("priority", f "input.priority"),
   ("position", f "r.next_position"), ("legacy_revision", int 1), ("metadata", f "input.metadata"),
   ("deleted", .lit (.bool false)), ("created_at", f "now"), ("updated_at", f "now"),
   ("team", f "t.id"), ("team_key", f "t.key"), ("number", f "t.next_number"),
   ("state", f "s.id"), ("status", f "s.status"), ("external_key", f "input.external_key"),
   ("work_id", f "input.work_id"), ("created_by_worker", f "input.worker"),
   ("created_by_model", f "input.model")] ++
  (if child then [("parent_id", f "p.id")] else [])

/-- A numbered team issue an agent files. The `created` activity records the
authenticated creator and subscribes it, through the installed follow-ons. -/
def createTeamItem (child : Bool) : Command where
  name := if child then "agent_create_team_child_item" else "agent_create_team_item"
  params := createInputs ++ (if child then [refParam "parent" itemT] else [])
  bindings := [bindInput "r" rootT "root", bindInput "s" stateT "state",
    bindField "t" teamT "s" "team"] ++ (if child then [bindInput "p" itemT "parent"] else [])
  checks := createChecks ++ (if child then [
    check "invalid_issue_parent" "Choose a project or milestone."
      (either (fieldIs "p.kind" "project") (fieldIs "p.kind" "milestone")),
    check "deleted_issue_parent" "The project or milestone was deleted." (neg (f "p.deleted")),
    check "wrong_parent_tracker" "Choose a parent in this tracker." (eq (f "p.root") (f "r.id"))] else [])
  effects := [
    .update "r" [("next_position", .add (f "r.next_position") (int 1))],
    .update "t" [("next_number", .add (f "t.next_number") (int 1))],
    .create "i" itemT (createdItem child)] ++
    (if child then [.create "edge" "tracker_placement" [("item", f "i.id"), ("anchor", f "p.id"),
      ("position", f "r.next_position"), ("direct", .lit (.bool true))]] else []) ++
    [audit (str "created")]

/-! ## Claims under a parent session -/

/-- A chat that claims work for its subagents first claims it with `agent_claim_item`
(the subagent's worker name) and, in the same batch, links that session to its own live
session. Both sessions belong to the same key. -/
def linkParentSession : Command where
  name := "agent_link_parent_session"
  params := [sessionParam, refParam "parent_session" sessionT] ++ identity
  bindings := sessionBindings ++ [bindInput "ps" sessionT "parent_session"]
  checks := [currentClaim, holder, stillLive,
    check "parent_session_set" "This session already has a parent." (neg (isSet (f "c.parent_session"))),
    check "parent_session_self" "Choose another session as the parent." (neg (eq (f "ps.id") (f "c.id"))),
    check "parent_session_closed" "Claim under one of your own active sessions." (fieldIs "ps.state" "active"),
    check "parent_session_holder" "Claim under one of your own active sessions." (eq (f "ps.holder") (f "actor")),
    check "parent_session_expired" "Renew the parent session first; its lease has ended."
      (lt (f "now") (f "ps.lease_until"))]
  effects := [.update "c" [("parent_session", f "ps.id")], audit (str "parent_linked") (f "c.id")]

/-! ## Claim-checked edits -/

def moveTeamItem : Command where
  name := "agent_move_team_item"
  params := [sessionParam] ++ identity ++ [refParam "state" stateT]
  bindings := sessionBindings ++ [bindInput "s" stateT "state"]
  checks := claimChecks ++ [
    check "wrong_team" "Choose a workflow state from this issue's team." (eq (f "s.team") (f "i.team")),
    stateAvailable, notDoneState, archiveCheck,
    check "duplicate_workflow_transition_required"
      "Resolve the duplicate and change its workflow in the same checked command."
      (neg (isSet (f "i.duplicate_canonical")))]
  effects := [.update "i" [("state", f "s.id"), ("status", f "s.status"), ("updated_at", f "now")],
    renew, audit (str "moved") (f "c.id")]

def teamlessStatuses : List String := ["backlog", "todo", "in_progress", "in_review", "canceled"]
def teamlessStatus : Expr := isOneOf (f "input.status") teamlessStatuses

def setItemStatus : Command where
  name := "agent_set_item_status"
  params := [sessionParam] ++ identity ++ [param "status" .str]
  bindings := sessionBindings
  checks := claimChecks ++ [
    check "team_issue_status" "Use agent_move_team_item with a workflow state for a team issue."
      (neg (isSet (f "i.team"))),
    check "status_not_allowed"
      "Choose backlog, todo, in_progress, in_review or canceled; finish with agent_finish_item and new evidence."
      teamlessStatus,
    check "duplicate_workflow_transition_required"
      "Resolve the duplicate and change its workflow in the same checked command."
      (neg (isSet (f "i.duplicate_canonical")))]
  effects := [.update "i" [("status", f "input.status"), ("updated_at", f "now")],
    renew, audit (str "moved") (f "c.id")]

/-- The whole metadata object. The caller reads the item, merges its keys into that
JSON object and sends it with `expected_revisions`, so a concurrent change refuses
instead of being lost. -/
def setItemMetadata : Command where
  name := "agent_set_item_metadata"
  params := [sessionParam] ++ identity ++ [param "metadata" .text]
  bindings := sessionBindings
  checks := claimChecks ++ [
    check "empty_metadata" "Send the whole metadata object, even when it is empty." (neg (fieldIs "input.metadata" ""))]
  effects := [.update "i" [("metadata", f "input.metadata"), ("updated_at", f "now")],
    renew, audit (str "metadata") (f "c.id")]

def bindItemTeam : Command where
  name := "agent_bind_item_team"
  params := [sessionParam] ++ identity ++ [refParam "state" stateT]
  bindings := sessionBindings ++ [bindInput "s" stateT "state", bindField "t" teamT "s" "team"]
  checks := claimChecks ++ [
    check "item_has_team" "This issue already has a team; use agent_move_team_item." (neg (isSet (f "i.team"))),
    issueOnly, stateAvailable, notDoneState,
    check "wrong_tracker_root" "That team belongs to another tracker." (eq (f "t.root") (f "i.root")),
    check "deleted_team" "That team has been deleted." (neg (f "t.deleted")),
    check "issue_numbers_exhausted" "That team has no more issue numbers."
      (lt (f "t.next_number") (int 2147483647)),
    check "workflow_state_archiving" "Choose another state while this one is being archived."
      (neg (isSet (f "s.archive_pending")))]
  effects := [
    .update "t" [("next_number", .add (f "t.next_number") (int 1))],
    .update "i" [("team", f "t.id"), ("team_key", f "t.key"), ("number", f "t.next_number"),
      ("state", f "s.id"), ("status", f "s.status"), ("updated_at", f "now")],
    renew, audit (str "team_bound") (f "c.id")]

def endOutcome : Expr := isOneOf (f "input.outcome") ["completed", "released", "failed"]

def endClaimWithOutcome : Command where
  name := "agent_end_claim_with_outcome"
  params := [sessionParam] ++ identity ++ [param "outcome" .str, param "note" .markdown false]
  bindings := sessionBindings
  checks := [currentClaim, holder, stillLive,
    check "unknown_outcome" "Choose completed, released or failed." endOutcome]
  effects := [
    .update "c" [("state", str "released"), ("ended_at", f "now"), ("end_reason", f "input.outcome")],
    audit (f "input.outcome") (f "c.id") (f "input.note")]

/-! ## Blocking links -/

def relationChecks : List Check :=
  [check "relations_loading" "Wait for the captured issue relations to finish loading." (f "g.ready"),
   check "blocker_workspace" "Choose a blocker in this workspace." (eq (f "b.root") (f "g.root")),
   check "item_workspace" "Choose an issue in this workspace." (eq (f "i.root") (f "g.root")),
   check "blocker_self" "Choose two different issues." (neg (eq (f "b.id") (f "i.id"))),
   check "blocker_kind" "Choose an issue as the blocker." (fieldIs "b.kind" "issue"),
   issueOnly,
   check "blocker_deleted" "Choose a blocker that has not been deleted." (neg (f "b.deleted")),
   liveItem]

def acyclic : Expr :=
  either (eq (f "i.active_outgoing_blockers") (int 0)) (eq (f "b.active_incoming_blockers") (int 0))

def acyclicCheck : Check :=
  check "blocker_cycle_unproved"
    "This issue already blocks others and the blocker is itself blocked; ask a workspace owner to add it with the checked blocker commands."
    acyclic

def fanoutCheck : Check :=
  check "blocker_status_fanout" "Reduce the blocker's outgoing links before adding another."
    (lt (f "b.retained_outgoing_relations") (int 128))

def createBlocker (session : Expr) : List KernelApp.Effect :=
  [.create "r" relationT [("root", f "g.root"), ("source", f "b.id"), ("target", f "i.id"),
    ("kind", str "blocks"), ("source_key", f "b.position"), ("target_key", f "i.position"),
    ("active", .lit (.bool true)), ("revision", int 1), ("created_by", f "actor"),
    ("created_at", f "now"), ("updated_at", f "now")],
   audit (str "blocker_added") session]

def addBlocker : Command where
  name := "agent_add_blocker"
  params := [sessionParam] ++ identity ++ [refParam "set" relationSetT, refParam "blocker" itemT]
  bindings := sessionBindings ++ [bindInput "g" relationSetT "set", bindInput "b" itemT "blocker"]
  checks := claimChecks ++ relationChecks ++ [acyclicCheck, fanoutCheck]
  effects := createBlocker (f "c.id") ++ [renew]

/-- The agent that filed an issue may give it blockers before anyone claims it, for
example in the same batch as `agent_create_team_item`. -/
def addCreatedItemBlocker : Command where
  name := "agent_add_created_item_blocker"
  params := [refParam "item" itemT] ++ identity ++ [refParam "set" relationSetT, refParam "blocker" itemT]
  bindings := [bindInput "i" itemT "item", bindInput "g" relationSetT "set", bindInput "b" itemT "blocker"]
  checks := relationChecks ++ [
    check "not_item_creator" "Only the agent that filed this issue may add its blockers without a claim."
      (eq (f "i.creator_id") (f "actor")),
    check "not_creating_worker" "Use the worker name that filed this issue."
      (eq (f "i.created_by_worker") (f "input.worker")),
    check "already_claimed" "Add blockers through the claim: agent_add_blocker."
      (eq (f "i.active_agent_sessions") (int 0)),
    acyclicCheck, fanoutCheck]
  effects := createBlocker (.lit .none)

def changeBlocker (restore : Bool) : Command where
  name := if restore then "agent_restore_blocker" else "agent_remove_blocker"
  params := [sessionParam] ++ identity ++
    [refParam "set" relationSetT, refParam "relation" relationT, param "expected_revision" .int]
  bindings := sessionBindings ++ [bindInput "g" relationSetT "set", bindInput "r" relationT "relation",
    bindField "b" itemT "r" "source"]
  checks := claimChecks ++ [
    check "relations_loading" "Wait for the captured issue relations to finish loading." (f "g.ready"),
    check "relation_workspace" "Choose a link in this workspace." (eq (f "r.root") (f "g.root")),
    check "relation_not_blocking" "Choose a blocking link." (fieldIs "r.kind" "blocks"),
    check "relation_not_this_item" "Choose a link that blocks the issue you hold." (eq (f "r.target") (f "i.id")),
    check "stale_relation_revision" "Read the link again and send its current revision."
      (eq (f "r.revision") (f "input.expected_revision"))] ++
    (if restore then [
      check "relation_active" "This link is already active." (neg (f "r.active")),
      check "blocker_deleted" "Choose a blocker that has not been deleted." (neg (f "b.deleted")),
      acyclicCheck, fanoutCheck]
     else [check "relation_removed" "This link was already removed." (f "r.active")])
  effects := [
    .update "r" [("active", .lit (.bool restore)), ("revision", .add (f "r.revision") (int 1)),
      ("updated_at", f "now")],
    renew, audit (str (if restore then "blocker_restored" else "blocker_removed")) (f "c.id")]

def commands : List Command :=
  [createTeamItem false, createTeamItem true, linkParentSession, moveTeamItem, setItemStatus,
   setItemMetadata, bindItemTeam, endClaimWithOutcome, addBlocker, addCreatedItemBlocker,
   changeBlocker false, changeBlocker true]

/-! ## Activity feed

A comment records itself on its issue (`feed_comment`); the issue's own update then
writes the feed row, because only the issue knows its creating and claiming agents. A
status or workflow state change writes a row the same way. Loading captured records
does not run follow-ons, so captured history needs its rows written by the loader. -/

def assign (field : String) (value : Expr) : Assignment := { fieldID := field, expression := value }
def createAction (id type : String) (fields : List Assignment) : Action :=
  { id := id, kind := .create, typeID := type, generation := 1, fields := fields }
def updateAction (id type target : String) (fields : List Assignment) : Action :=
  { id := id, kind := .update, typeID := type, generation := 1, fields := fields, targetField := some target }
def old (field : String) : Expr := f ("__derive_old_" ++ field)
def updating : Expr := fieldIs "__derive_event" "update"

def commentToItem : FollowOn where
  id := "tracker_feed_comment_to_item"
  typeID := "tracker_comment"
  generation := 1
  condition := fieldIs "__derive_event" "create"
  actions := [updateAction "note_comment" itemT "item"
    [assign "feed_comment" (f "__derive_record"), assign "feed_comment_author" (f "author_id"),
      assign "feed_comment_at" (f "created_at")]]

def watchers : List Assignment :=
  [assign "root" (f "root"), assign "item" (f "__derive_record"), assign "status" (f "status"),
   assign "state" (f "state"), assign "created_by_worker" (f "created_by_worker"),
   assign "claim_worker" (f "agent_worker"), assign "creator_id" (f "creator_id"),
   assign "assignee_id" (f "assignee_id")]

def itemComment : FollowOn where
  id := "tracker_feed_item_comment"
  typeID := itemT
  generation := 1
  condition := both updating (both (isSet (f "feed_comment")) (neg (eq (f "feed_comment") (old "feed_comment"))))
  actions := [createAction "feed_comment_row" feedT (watchers ++ [assign "kind" (str "commented"),
    assign "comment" (f "feed_comment"), assign "actor_id" (f "feed_comment_author"),
    assign "occurred_at" (f "feed_comment_at")])]

def statusChanged : Expr := neg (eq (f "status") (old "status"))
def stateChanged : Expr := both (isSet (f "state")) (neg (eq (f "state") (old "state")))

def itemStatus : FollowOn where
  id := "tracker_feed_item_status"
  typeID := itemT
  generation := 1
  condition := both updating (either statusChanged stateChanged)
  actions := [createAction "feed_status_row" feedT (watchers ++ [
    assign "kind" (.ite statusChanged (str "status_changed") (str "workflow_state_changed")),
    assign "previous_status" (old "status"), assign "previous_state" (old "state"),
    assign "occurred_at" (f "updated_at")])]

def views : List View :=
  [relatedView "agent_feed" rootT feedT [("occurred_at", false)]
     (str "comment or status change") (relation := "root"),
   relatedView "agent_item_feed" itemT feedT [("occurred_at", false)]
     (str "comment or status change on this issue") (relation := "item"),
   relatedView "agent_child_sessions" sessionT sessionT [("claimed_at", false)]
     (str "session claimed under this one") (relation := "parent_session")]

/-! ## Rationale -/

def lbl (s : Subject) (text : String) (unit : Option String := none) : Note :=
  { subject := s, label := text, unit := unit }
def why (s : Subject) (text : String) : Note := { subject := s, purpose := text }

def inputLabel (name : String) : String × Option String :=
  match name with
  | "root" => ("Tracker workspace", none)
  | "state" => ("Workflow state", none)
  | "worker" => ("Agent name", none)
  | "model" => ("Model", none)
  | "title" => ("Title", none)
  | "description" => ("Description", none)
  | "priority" => ("Priority", some "priority levels")
  | "metadata" => ("Metadata object", none)
  | "external_key" => ("External key", none)
  | "work_id" => ("Work id", none)
  | "parent" => ("Project or milestone", none)
  | "item" => ("Issue", none)
  | "parent_session" => ("Parent session", none)
  | "lease_seconds" => ("Lease length", some "seconds")
  | "session" => ("Agent session", none)
  | "status" => ("Status", none)
  | "outcome" => ("How the work ended", none)
  | "note" => ("Note", none)
  | "set" => ("Issue relation set", none)
  | "blocker" => ("Blocking issue", none)
  | "relation" => ("Blocking link", none)
  | "expected_revision" => ("Seen link revision", some "revisions")
  | other => (other, none)

def purposes : List (String × String) :=
  [("agent_create_team_item", "File a numbered team issue for an agent with its metadata and keys."),
   ("agent_create_team_child_item", "File a numbered team issue under a project or milestone for an agent."),
   ("agent_link_parent_session", "Record that a claim was made for a subagent under the caller's live session."),
   ("agent_move_team_item", "Move a claimed team issue to another open workflow state."),
   ("agent_set_item_status", "Change a claimed teamless issue's open status."),
   ("agent_set_item_metadata", "Replace a claimed issue's metadata with the merged object."),
   ("agent_bind_item_team", "Give a claimed teamless issue a team, number and workflow state."),
   ("agent_end_claim_with_outcome", "End the current claim as completed, released or failed."),
   ("agent_add_blocker", "Record that another issue blocks the claimed issue."),
   ("agent_add_created_item_blocker", "Record a blocker on an issue the agent filed and nobody holds."),
   ("agent_remove_blocker", "Remove a blocking link from the claimed issue."),
   ("agent_restore_blocker", "Restore a removed blocking link on the claimed issue.")]

def feedLabels : List (String × String) :=
  [("root", "Tracker workspace"), ("item", "Issue"), ("kind", "What happened"),
   ("comment", "Comment"), ("actor_id", "Comment author"), ("status", "Status after"),
   ("previous_status", "Status before"), ("state", "Workflow state after"),
   ("previous_state", "Workflow state before"), ("created_by_worker", "Agent that filed the issue"),
   ("claim_worker", "Agent that last claimed the issue"), ("creator_id", "Issue creator"),
   ("assignee_id", "Issue assignee"), ("occurred_at", "When it happened")]

def notes : List Note :=
  [lbl (.field itemT "work_id") "Work id", lbl (.field itemT "created_by_worker") "Agent that filed the issue",
   lbl (.field itemT "created_by_model") "Model that filed the issue",
   lbl (.field itemT "feed_comment") "Latest comment", lbl (.field itemT "feed_comment_author") "Latest comment author",
   lbl (.field itemT "feed_comment_at") "When the latest comment was written",
   lbl (.field sessionT "parent_session") "Parent session"] ++
  feedLabels.map (fun (field, text) => lbl (.field feedT field) text) ++
  (commands.flatMap fun c => c.params.map fun p =>
    let (text, unit) := inputLabel p.name
    lbl (.input c.name p.name) text unit) ++
  purposes.map (fun (name, text) => why (.command name) text) ++
  [why (.view "agent_feed") "Read comments and status changes across issues, newest first.",
   why (.view "agent_item_feed") "Read an issue's comments and status changes, newest first.",
   why (.view "agent_child_sessions") "List the sessions claimed under a parent session."]

def cond (id meaning question : String) (holds : Expr) (yes no : Record) : Condition :=
  { id := id, meaning := meaning, question := question, holds := .expr holds,
    examples := [⟨yes, true⟩, ⟨no, false⟩] }

def conditions : List Condition :=
  [cond "agent_parity_priority_range" "The priority is between zero and four." "Is the priority valid?"
     priorityRange [("input.priority", .int 2)] [("input.priority", .int 5)],
   cond "agent_parity_ordinary_state" "The workflow state is active and ordinary." "Is the state ordinary?"
     ordinaryState [("s.active", .bool true), ("s.system", .bool false)]
     [("s.active", .bool true), ("s.system", .bool true)],
   cond "agent_parity_archive_destination" "The state is not being archived unless the issue is already in it."
     "Can the issue move to this state?" archiveDestination
     [] [("s.archive_pending", .str "archive"), ("i.state", .str "a"), ("s.id", .str "b")],
   cond "agent_parity_holder" "The actor and worker hold this active session." "Does the caller hold this claim?"
     holderHolds [("c.state", .str "active"), ("c.holder", .str "key"), ("actor", .str "key"),
       ("c.worker", .str "w"), ("input.worker", .str "w")] [],
   cond "agent_parity_parent_kind" "The parent is a project or milestone." "Is the parent a project or milestone?"
     (either (fieldIs "p.kind" "project") (fieldIs "p.kind" "milestone"))
     [("p.kind", .str "project")] [("p.kind", .str "issue")],
   cond "agent_parity_teamless_status" "The status is an open status an agent may set." "Is the status allowed?"
     teamlessStatus [("input.status", .str "in_review")] [("input.status", .str "done")],
   cond "agent_parity_end_outcome" "The outcome is completed, released or failed." "Is the outcome known?"
     endOutcome [("input.outcome", .str "failed")] [("input.outcome", .str "done")],
   cond "agent_parity_acyclic" "The issue blocks nothing yet or the blocker is blocked by nothing."
     "Does the new link keep the blocking graph acyclic?" acyclic
     [("i.active_outgoing_blockers", .int 0), ("b.active_incoming_blockers", .int 3)]
     [("i.active_outgoing_blockers", .int 1), ("b.active_incoming_blockers", .int 1)]]

/-! ## The successor -/

def upgrade (base : App) : App :=
  { base with
    version := base.version + 1
    types := base.types.map extendType ++ [feed]
    followOns := base.followOns ++ [commentToItem, itemComment, itemStatus]
    commands := base.commands ++ commands
    views := base.views ++ views
    rationale := { base.rationale with
      conditions := base.rationale.conditions ++ conditions
      notes := base.rationale.notes ++ notes
      actors := base.rationale.actors.map fun actor =>
        if actor.id == "work_agent" then { actor with calls := actor.calls ++ commands.map (·.name) }
        else actor } }

end LinearPreview.AgentParity

namespace LinearPreview

def devV74AgentParity : Memex.KernelApp.App := AgentParity.upgrade devV73TeamKeyHistory
def mAgentParity : Memex.KernelApp.Migration := {}

end LinearPreview
