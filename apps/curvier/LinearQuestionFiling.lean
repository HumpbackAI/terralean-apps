import LinearReimport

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
