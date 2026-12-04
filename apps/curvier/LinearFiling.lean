import LinearReimport

/-! Two upgrades for questions that other apps file as issues: version 2 files them,
version 3 lets the destination team's owner approve and revoke a source. -/

section

/-!
# Durable origins for filed assumption questions

Build this module with the retained source bundle of the installed `linear` v1.
The new command is restricted to workspace owners and admins. It files into the
active Platform Todo state. A future destination grant must also authorize the
source install and question before a worker calls this command.

Keep the origin across issue moves, deletions, receipt expiry and key rotation.
On a repeat, look up the marker by both source IDs and read its issue reference.
The kernel commits the marker, issue, audit and tracker counters in one transaction.
Older filings have no marker and require reconciliation before automatic filing.
-/

open Memex Memex.KernelApp Memex.KernelAppStd Memex.DerivedTypes

namespace LinearPreview.QuestionFiling

open AgentParity (rootT teamT itemT createTeamItem lbl why inputLabel)

def originT : String := "tracker_question_origin"

def originFields : List (String × String) :=
  [("source_install", "Source app installation"), ("source_question", "Source assumption question")]

def origin : RecordType where
  id := originT
  fields := [ref "root" rootT, ref "item" itemT] ++
    originFields.map (fun (field, _) => fld field .uuid true)
  uniques := [["source_install", "source_question"]]
  appendOnly := true

def fileQuestion : Command :=
  let create := createTeamItem false
  { create with
    name := "agent_file_assumption_question"
    roles := ["owner", "admin"]
    params := create.params ++ [refParam "team" teamT] ++
      originFields.map (fun (field, _) => param field .uuid)
    checks := create.checks ++ [
      check "wrong_question_filing_team" "Choose a workflow state from the supplied Platform team."
        (eq (f "t.id") (f "input.team")),
      check "question_filing_requires_platform" "Choose the Platform team."
        (fieldIs "t.key" "PLATFORM"),
      check "wrong_question_filing_state" "Choose the active Platform Todo state."
        (fieldIs "s.key" "todo"),
      check "question_filing_requires_unstarted" "Choose the unstarted Platform Todo state."
        (fieldIs "s.category" "unstarted"),
      check "wrong_question_filing_status" "Choose the Platform state with Todo status."
        (fieldIs "s.status" "todo"),
      check "workflow_state_archiving" "Resolve the Platform Todo archive request, then retry."
        (neg (isSet (f "s.archive_pending")))]
    effects := create.effects ++ [
      .create "origin" originT [("root", f "r.id"), ("item", f "i.id"),
        ("source_install", f "input.source_install"), ("source_question", f "input.source_question")]] }

def notes : List Note :=
  [why (.command fileQuestion.name)
    "File a Platform Todo issue and atomically keep its unique source assumption question.",
   lbl (.field originT "root") "Tracker workspace",
   lbl (.field originT "item") "Filed issue",
   lbl (.input fileQuestion.name "team") "Platform team"] ++
  (originFields.flatMap fun (field, label) =>
    [lbl (.field originT field) label, lbl (.input fileQuestion.name field) label]) ++
  ((createTeamItem false).params.map fun parameter =>
    let (label, unit) := inputLabel parameter.name
    lbl (.input fileQuestion.name parameter.name) label unit)

def upgrade (base : App) : App :=
  { base with
    version := base.version + 1
    types := base.types ++ [origin]
    commands := base.commands ++ [fileQuestion]
    rationale := { base.rationale with notes := base.rationale.notes ++ notes } }

end LinearPreview.QuestionFiling

namespace LinearPreview

def durableQuestionFilingV2 : App := QuestionFiling.upgrade reimportV1
def mQuestionFiling : Migration := {}

end LinearPreview

end

section

/-! # Destination owner consent for assumption filing

One slot identifies the source workspace, app installation and scope. It points to
the current approval. Approvals and revocations are append-only evidence. The
destination owner pins the job declaration digest and an expiry. The filing command
is the one retained from v2.

The runtime must independently match the authenticated job to the source slot,
compare its exact declaration digest, and check the current approval and expiry.
These declarations store consent for that check.
-/

open Memex Memex.KernelApp Memex.KernelAppStd Memex.DerivedTypes

namespace LinearPreview.FilingGrant

open AgentParity (rootT teamT stateT lbl why cond)

def slotT : String := "tracker_filing_grant_slot"
def grantT : String := "tracker_filing_grant"
def revocationT : String := "tracker_filing_grant_revocation"

def sourceFields : List String := ["source_workspace", "source_install", "source_scope"]

def slot : RecordType where
  id := slotT
  fields := [ref "root" rootT, ref "current_grant" grantT false] ++
    sourceFields.map (fun name => fld name .uuid true)
  uniques := [sourceFields]

def grant : RecordType where
  id := grantT
  fields := sourceFields.map (fun name => fld name .uuid true) ++
    [fld "source_declaration_digest" .str true,
    ref "target_root" rootT, ref "target_team" teamT, ref "target_state" stateT,
    fld "target_command" .str true, fld "approved_by" .uuid true,
    fld "approved_at" .timestamp true, fld "expires_at" .timestamp true]
  queryable := ["source_install"]
  appendOnly := true

def revocation : RecordType where
  id := revocationT
  fields := [ref "grant" grantT, fld "revoked_by" .uuid true, fld "revoked_at" .timestamp true]
  uniques := [["grant"]]
  appendOnly := true

def destinationChecks : List Check :=
  let codes := ["wrong_tracker_root", "deleted_team", "unavailable_state",
    "wrong_question_filing_team", "question_filing_requires_platform",
    "wrong_question_filing_state", "question_filing_requires_unstarted",
    "wrong_question_filing_status", "workflow_state_archiving"]
  QuestionFiling.fileQuestion.checks.filter fun c => codes.contains c.code

def emptyPointer : Expr :=
  neg (either (isSet (f "k.current_grant")) (isSet (f "input.previous_grant")))

def checkedPointer : Expr :=
  either (eq (f "k.current_grant") (f "input.previous_grant")) emptyPointer

def conditions : List Condition :=
  [cond "filing_grant_pointer_empty" "The slot and request both have no previous approval."
    "Are both approval references absent?" emptyPointer [] [("k.current_grant", .str "grant")],
   cond "filing_grant_pointer_checked" "The request names the approval currently held by the slot."
    "Does the requested approval match the slot?" checkedPointer
    [("k.current_grant", .str "grant"), ("input.previous_grant", .str "grant")]
    [("k.current_grant", .str "other"), ("input.previous_grant", .str "grant")]]

def approve (first : Bool) : Command where
  name := if first then "owner_grant_assumption_filing" else "owner_regrant_assumption_filing"
  roles := ["owner"]
  params := [refParam "root" rootT, refParam "team" teamT, refParam "state" stateT,
    param "source_declaration_digest" .str, param "expires_at" .timestamp] ++
    (if first then sourceFields.map (fun name => param name .uuid)
     else [refParam "slot" slotT, refParam "previous_grant" grantT false])
  bindings := QuestionFiling.fileQuestion.bindings ++
    (if first then [] else
      [bindInput "k" slotT "slot", bindField "p" grantT "k" "current_grant" true])
  checks := destinationChecks ++
    [check "empty_filing_digest" "Enter the source job declaration digest."
       (neg (fieldIs "input.source_declaration_digest" "")),
     check "filing_grant_expired" "Choose an expiry after the current time."
       (lt (f "now") (f "input.expires_at"))] ++
    (if first then [] else [
      check "wrong_filing_grant_root" "Choose this source slot's tracker root."
        (eq (f "r.id") (f "k.root")),
      check "filing_grant_changed" "Read the slot and supply its current approval, if any."
        checkedPointer,
      check "filing_grant_active" "Revoke the current approval or wait until it expires."
        (neg (lt (f "now") (f "p.expires_at")))])
  effects :=
    let source := sourceFields.map fun name => (name, f ((if first then "input." else "k.") ++ name))
    [.create "g" grantT (source ++ [
      ("source_declaration_digest", f "input.source_declaration_digest"),
      ("target_root", f "r.id"), ("target_team", f "t.id"), ("target_state", f "s.id"),
      ("target_command", str QuestionFiling.fileQuestion.name),
      ("approved_by", f "actor"), ("approved_at", f "now"),
      ("expires_at", f "input.expires_at")])] ++
    (if first then
      [.create "k" slotT ([("root", f "r.id"), ("current_grant", f "g.id")] ++ source)]
    else [.update "k" [("current_grant", f "g.id")]])

/-- A stale revocation cannot clear a later grant. The audit record points to the exact
approval it ended. -/
def revoke : Command where
  name := "owner_revoke_assumption_filing"
  roles := ["owner"]
  params := [refParam "slot" slotT, refParam "grant" grantT]
  bindings := [bindInput "k" slotT "slot", bindInput "g" grantT "grant"]
  checks := [check "filing_grant_changed" "Read the slot and revoke its current approval."
    (eq (f "k.current_grant") (f "g.id"))]
  effects := [.update "k" [("current_grant", .lit .none)],
    .create "e" revocationT [("grant", f "g.id"), ("revoked_by", f "actor"), ("revoked_at", f "now")]]

def types : List RecordType := [slot, grant, revocation]
def commands : List Command := [approve true, approve false, revoke]

def fieldLabel : String → String
  | "root" | "target_root" => "Tracker root"
  | "team" | "target_team" => "Platform team"
  | "state" | "target_state" => "Todo workflow state"
  | "source_workspace" => "Source workspace"
  | "source_install" => "Source app installation"
  | "source_scope" => "Source scope"
  | "source_declaration_digest" => "Source job declaration digest"
  | "target_command" => "Filing command"
  | "slot" => "Source grant slot"
  | "current_grant" => "Current approval"
  | "grant" => "Approval to revoke"
  | "previous_grant" => "Checked previous approval"
  | "approved_by" => "Authenticated approver"
  | "approved_at" => "Approval time"
  | "expires_at" => "Expiry time"
  | "revoked_by" => "Authenticated revoker"
  | "revoked_at" => "Revocation time"
  | name => name

def notes : List Note :=
  [why (.command (approve true).name) "Approve an exact source job to file into Platform Todo.",
   why (.command (approve false).name) "Approve a source again after its prior approval ends.",
   why (.command revoke.name) "End the exact current approval and record who revoked it."] ++
  (types.flatMap fun t => t.fields.map fun field => lbl (.field t.id field.id) (fieldLabel field.id)) ++
  (commands.flatMap fun c => c.params.map fun input => lbl (.input c.name input.name) (fieldLabel input.name))

def upgrade (base : App) : App :=
  { base with
    version := base.version + 1
    types := base.types ++ types
    commands := base.commands ++ commands
    rationale := { base.rationale with
      conditions := base.rationale.conditions ++ conditions
      notes := base.rationale.notes ++ notes
      actors := base.rationale.actors ++ [{
        id := "filing_owner"
        name := "Destination owner"
        kind := .person
        calls := commands.map (·.name)
        reads := [(slotT, "current_grant"), (grantT, "expires_at")]
        note := "Approves an exact source job and revokes its grant." }] } }

end LinearPreview.FilingGrant

namespace LinearPreview

def durableFilingGrantV3 : App := FilingGrant.upgrade durableQuestionFilingV2
def mFilingGrant : Migration := {}

end LinearPreview

end
