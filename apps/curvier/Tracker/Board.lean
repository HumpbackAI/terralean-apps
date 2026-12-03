import Tracker.Kit

/-!
# The first board

Teams, workflow states and issues on one board. An issue takes the next number of its team
and keeps a copy of its state's details, so a receipt carries its own display context.
-/

open Memex Memex.KernelApp Memex.KernelAppStd Memex.DerivedTypes

namespace Curvier

/-! Expressions and checks that several commands share. -/

def emptyTeamKey : Check := check "empty_team_key" "Enter a team key." (fieldIsNot "input.key" "")

def emptyTeamName : Check :=
  check "empty_team_name" "Enter a team name." (fieldIsNot "input.name" "")

def emptyTitle : Check := check "empty_title" "Enter an issue title." (fieldIsNot "input.title" "")

def priorityRange : Expr :=
  both (atLeast (f "input.priority") 0) (neg (lt (int 4) (f "input.priority")))

def invalidPriority : Check :=
  check "invalid_priority" "Choose an issue priority from zero through four." priorityRange

def editStateAllowed : Expr := either (neg (isSet (f "input.state"))) (eq (f "s.team") (f "i.team"))

def wrongTeam : Check :=
  check "wrong_team" "That workflow state belongs to another team." editStateAllowed

namespace Board

/-! ## Record types -/

def team : RecordType where
  id := "team"
  fields := [fld "key" .str true, fld "name" .str true, fld "next_number" .int true]
  uniques := [["key"]]

def workflowState : RecordType where
  id := "workflow_state"
  fields := [ref "team" "team", fld "key" .str true, fld "name" .str true,
    choice "category" ["triage", "backlog", "unstarted", "started", "completed", "canceled"],
    fld "position" .int true, fld "issue_count" .int true]
  uniques := [["team", "key"]]

def issue : RecordType where
  id := "issue"
  fields := [ref "team" "team", fld "team_key" .str true, fld "number" .int true,
    fld "title" .str true, fld "description" .markdown true, fld "priority" .int true,
    ref "state" "workflow_state",
    choice "state_category" ["triage", "backlog", "unstarted", "started", "completed", "canceled"],
    fld "state_key" .str true, fld "state_name" .str true, fld "state_position" .int true,
    fld "created_at" .timestamp true, fld "updated_at" .timestamp true]
  uniques := [["team", "number"], ["team_key", "number"]]
  queryable := ["team_key", "number"]

def types : List RecordType := [team, workflowState, issue]

/-! ## Counts -/

def rollups : List RelationRollup := [
  rollup "workflow_state_issue_count" "workflow_state" "issue_count" "issue" "state" .count]

/-! ## Commands -/

def createTeam : Command where
  name := "create_team"
  params := [param "key" .str, param "name" .str]
  checks := [emptyTeamKey, emptyTeamName]
  effects := [
    .create "t" "team" [("key", f "input.key"), ("name", f "input.name"), ("next_number", int 1)]]

def addState : Command where
  name := "add_state"
  params := [refParam "team" "team", param "key" .str, param "name" .str, param "category" .enum,
    param "position" .int]
  bindings := [bindInput "t" "team" "team"]
  checks := [check "empty_state_key" "Enter a workflow state key." (fieldIsNot "input.key" ""),
    check "empty_state_name" "Enter a workflow state name." (fieldIsNot "input.name" "")]
  effects := [
    .create "s" "workflow_state" [("team", f "t.id"), ("key", f "input.key"),
      ("name", f "input.name"), ("category", f "input.category"), ("position", f "input.position")]]

def createIssue : Command where
  name := "create_issue"
  params := [refParam "state" "workflow_state", param "title" .str,
    param "description" .markdown false, param "priority" .int false]
  bindings := [bindInput "s" "workflow_state" "state", bindField "t" "team" "s" "team"]
  checks := [emptyTitle, invalidPriority]
  effects := [.update "t" [("next_number", plus "t.next_number" (int 1))],
    .create "i" "issue" [("team", f "t.id"), ("team_key", f "t.key"), ("number", f "t.next_number"),
      ("title", f "input.title"),
      ("description", .ite (isSet (f "input.description")) (f "input.description") (str "")),
      ("priority", .ite (isSet (f "input.priority")) (f "input.priority") (int 0)),
      ("created_at", f "now"), ("updated_at", f "now"), ("state", f "s.id"),
      ("state_category", f "s.category"), ("state_key", f "s.key"), ("state_name", f "s.name"),
      ("state_position", f "s.position")]]

def editIssue : Command where
  name := "edit_issue"
  params := [refParam "issue" "issue", param "title" .str false,
    param "description" .markdown false, refParam "state" "workflow_state" false,
    param "priority" .int false]
  bindings := [bindInput "i" "issue" "issue",
    bindInput "s" "workflow_state" "state" (optional := true)]
  checks := [emptyTitle, invalidPriority, wrongTeam]
  effects := [
    .update "i" [("title", .ite (isSet (f "input.title")) (f "input.title") (f "i.title")),
      ("description", .ite (isSet (f "input.description")) (f "input.description")
          (f "i.description")),
      ("priority", .ite (isSet (f "input.priority")) (f "input.priority") (f "i.priority")),
      ("updated_at", f "now"), ("state", .ite (isSet (f "input.state")) (f "s.id") (f "i.state")),
      ("state_category", .ite (isSet (f "input.state")) (f "s.category") (f "i.state_category")),
      ("state_key", .ite (isSet (f "input.state")) (f "s.key") (f "i.state_key")),
      ("state_name", .ite (isSet (f "input.state")) (f "s.name") (f "i.state_name")),
      ("state_position", .ite (isSet (f "input.state")) (f "s.position") (f "i.state_position"))]]

def moveIssue : Command where
  name := "move_issue"
  params := [refParam "issue" "issue", refParam "state" "workflow_state"]
  bindings := [bindInput "i" "issue" "issue", bindInput "s" "workflow_state" "state"]
  checks := [
    check "wrong_team" "That workflow state belongs to another team." (eq (f "s.team") (f "i.team"))]
  effects := [
    .update "i" [("state", f "s.id"), ("state_category", f "s.category"), ("state_key", f "s.key"),
      ("state_name", f "s.name"), ("state_position", f "s.position"), ("updated_at", f "now")]]

def commands : List Command := [createTeam, addState, createIssue, editIssue, moveIssue]

/-! ## Views -/

def teamStatesView : View where
  name := "team_states"
  root := "team"
  member := "workflow_state"
  relation := "team"
  reason := f "member.category"
  sort := [{ field := "position" }]

def teamIssuesView : View where
  name := "team_issues"
  root := "team"
  member := "issue"
  relation := "team"
  reason := str "team issue"
  sort := [{ field := "number" }]

def stateIssuesView : View where
  name := "state_issues"
  root := "workflow_state"
  member := "issue"
  relation := "state"
  reason := str "column issue"
  sort := [{ field := "number", descending := true }]

def views : List View := [teamStatesView, teamIssuesView, stateIssuesView]

/-! ## Conditions -/

def conditions : List Condition := [
  { id := "title_supplied"
    meaning := "A title value is present when the caller provides any text, including empty text."
    holds := .expr (isSet (f "input.title"))
    examples := [{ env := [("input.title", .str "Fix the build")], holds := true },
        { env := [], holds := false }, { env := [("input.title", .str "")], holds := true }]
    question := "Did the caller provide a title value, counting empty text as provided?" },
  { id := "description_supplied"
    meaning := "An empty description is a provided value that can clear existing text."
    holds := .expr (isSet (f "input.description"))
    examples := [{ env := [("input.description", .str "")], holds := true },
        { env := [], holds := false }]
    question := "Did the caller provide a description value, counting empty text as provided?" },
  { id := "priority_supplied"
    meaning := "Zero is a provided priority value."
    holds := .expr (isSet (f "input.priority"))
    examples := [{ env := [("input.priority", .int 0)], holds := true },
        { env := [], holds := false }]
    question := "Did the caller provide a priority value, counting zero as provided?" },
  { id := "state_supplied"
    meaning := "The caller supplied a workflow state."
    holds := .expr (isSet (f "input.state"))
    examples := [{ env := [("input.state", .str "state")], holds := true },
        { env := [], holds := false }]
    question := "Did the caller supply a workflow state?" },
  { id := "priority_range"
    meaning := "A supplied priority is between zero and four."
    holds := .expr priorityRange
    examples := [{ env := [("input.priority", .int 4)], holds := true },
        { env := [("input.priority", .int 5)], holds := false }] },
  { id := "edit_state_allowed"
    meaning := "The edit leaves the state alone or moves the issue within its team."
    holds := .expr editStateAllowed
    examples := [
        { env := [("input.state", .str "state"), ("s.team", .str "T"), ("i.team", .str "T")]
          holds := true },
        { env := [("input.state", .str "state"), ("s.team", .str "S"), ("i.team", .str "T")]
          holds := false }] }]

/-! ## Decisions -/

def decisions : List AppDecision := [
  { id := "create_issue_description"
    question := "Which description should the issue store?"
    purpose := "Allow the caller to set the issue description when supplied."
    command := "create_issue"
    decides := .value "i" "description"
    outcomes := [
        { name := "Use supplied description"
          when := .cond "description_supplied"
          value := some (f "input.description") }]
    otherwise := { name := "Start with an empty description", value := some (str "") } },
  { id := "create_issue_priority"
    question := "Which priority should the issue store?"
    purpose := "Allow the caller to set the issue priority when supplied."
    command := "create_issue"
    decides := .value "i" "priority"
    outcomes := [
        { name := "Use supplied priority"
          when := .cond "priority_supplied"
          value := some (f "input.priority") }]
    otherwise := { name := "Start with no priority", value := some (int 0) } },
  { id := "edit_issue_title"
    question := "Which source does the title choice select when empty text counts as supplied?"
    purpose := "Use the supplied title, even when empty, or keep the stored title if omitted, with a separate check that rejects empty titles."
    command := "edit_issue"
    decides := .value "i" "title"
    outcomes := [
        { name := "Use supplied title"
          when := .cond "title_supplied"
          value := some (f "input.title") }]
    otherwise := { name := "Keep existing title", value := some (f "i.title") } },
  { id := "edit_issue_description"
    question := "Which description should the issue store?"
    purpose := "A supplied empty description clears the existing text, and omitting the description keeps the existing text."
    command := "edit_issue"
    decides := .value "i" "description"
    outcomes := [
        { name := "Use supplied description"
          when := .cond "description_supplied"
          value := some (f "input.description") }]
    otherwise := { name := "Keep existing description", value := some (f "i.description") } },
  { id := "edit_issue_priority"
    question := "Which priority should the issue store?"
    purpose := "A supplied priority of zero clears the priority, and omitting the priority keeps its current value."
    command := "edit_issue"
    decides := .value "i" "priority"
    outcomes := [
        { name := "Use supplied priority"
          when := .cond "priority_supplied"
          value := some (f "input.priority") }]
    otherwise := { name := "Keep existing priority", value := some (f "i.priority") } },
  { id := "edit_issue_state"
    question := "Which workflow state should the issue store?"
    purpose := "Allow the caller to set the issue workflow state when supplied."
    command := "edit_issue"
    decides := .value "i" "state"
    outcomes := [
        { name := "Use supplied workflow state"
          when := .cond "state_supplied"
          value := some (f "s.id") }]
    otherwise := { name := "Keep existing workflow state", value := some (f "i.state") } },
  { id := "edit_issue_state_category"
    question := "Which workflow category should the issue store?"
    purpose := "Allow the caller to set the issue workflow category when supplied."
    command := "edit_issue"
    decides := .value "i" "state_category"
    outcomes := [
        { name := "Use supplied workflow category"
          when := .cond "state_supplied"
          value := some (f "s.category") }]
    otherwise := { name := "Keep existing workflow category", value := some (f "i.state_category") } },
  { id := "edit_issue_state_key"
    question := "Which workflow state key should the issue store?"
    purpose := "Allow the caller to set the issue workflow state key when supplied."
    command := "edit_issue"
    decides := .value "i" "state_key"
    outcomes := [
        { name := "Use supplied workflow state key"
          when := .cond "state_supplied"
          value := some (f "s.key") }]
    otherwise := { name := "Keep existing workflow state key", value := some (f "i.state_key") } },
  { id := "edit_issue_state_name"
    question := "Which workflow state name should the issue store?"
    purpose := "Allow the caller to set the issue workflow state name when supplied."
    command := "edit_issue"
    decides := .value "i" "state_name"
    outcomes := [
        { name := "Use supplied workflow state name"
          when := .cond "state_supplied"
          value := some (f "s.name") }]
    otherwise := { name := "Keep existing workflow state name", value := some (f "i.state_name") } },
  { id := "edit_issue_state_position"
    question := "Which column position should the issue store?"
    purpose := "Allow the caller to set the issue column position when supplied."
    command := "edit_issue"
    decides := .value "i" "state_position"
    outcomes := [
        { name := "Use supplied column position"
          when := .cond "state_supplied"
          value := some (f "s.position") }]
    otherwise := { name := "Keep existing column position", value := some (f "i.state_position") } }]

/-! ## Labels and purposes -/

def notes : List Note := [
  label (.field "team" "key") "Team key",
  label (.field "team" "name") "Team name",
  label (.field "team" "next_number") "Next issue number" "issue numbers",
  label (.field "workflow_state" "team") "Team",
  label (.field "workflow_state" "key") "Workflow state key",
  label (.field "workflow_state" "name") "Workflow state name",
  label (.field "workflow_state" "category") "Workflow category",
  label (.field "workflow_state" "position") "Column position" "positions",
  label (.field "workflow_state" "issue_count") "Issues in this state" "issues",
  label (.field "issue" "team") "Team",
  label (.field "issue" "team_key") "Team key",
  label (.field "issue" "number") "Issue number" "issue numbers",
  label (.field "issue" "title") "Title",
  label (.field "issue" "description") "Description",
  label (.field "issue" "priority") "Priority" "priority levels",
  label (.field "issue" "state") "Workflow state",
  label (.field "issue" "state_category") "Workflow category",
  label (.field "issue" "state_key") "Workflow state key",
  label (.field "issue" "state_name") "Workflow state name",
  label (.field "issue" "state_position") "Column position" "positions",
  label (.field "issue" "created_at") "Created at" "microseconds",
  label (.field "issue" "updated_at") "Updated at" "microseconds",
  label (.input "create_team" "key") "Team key",
  label (.input "create_team" "name") "Team name",
  label (.input "add_state" "team") "Team",
  label (.input "add_state" "key") "Workflow state key",
  label (.input "add_state" "name") "Workflow state name",
  label (.input "add_state" "category") "Workflow category",
  label (.input "add_state" "position") "Column position" "positions",
  label (.input "create_issue" "state") "Workflow state",
  label (.input "create_issue" "title") "Title",
  label (.input "create_issue" "description") "Description",
  label (.input "create_issue" "priority") "Priority" "priority levels",
  label (.input "edit_issue" "issue") "Issue",
  label (.input "edit_issue" "title") "Title",
  label (.input "edit_issue" "description") "Description",
  label (.input "edit_issue" "state") "Workflow state",
  label (.input "edit_issue" "priority") "Priority" "priority levels",
  label (.input "move_issue" "issue") "Issue",
  label (.input "move_issue" "state") "Destination workflow state",
  purpose (.command "create_team") "Set up a team with its own issue numbering.",
  purpose (.command "add_state") "Add a column to the team's workflow.",
  purpose (.command "create_issue") "Give a new issue the next number in its team's sequence.",
  purpose (.command "edit_issue") "Save edits to the issue together.",
  purpose (.command "move_issue") "Move an issue to another column in its team's workflow.",
  purpose (.total "workflow_state" "issue_count") "Count the issues currently in this column.",
  purpose (.view "team_states") "Read a team's workflow columns in board order.",
  purpose (.view "team_issues") "Read a team's issues in issue number order.",
  purpose (.view "state_issues") "Read a column's issues starting with its newest issue numbers."]

/-! ## Actors -/

def actors : List Actor := [
  { id := "planner"
    name := "Planner"
    kind := .person
    calls := ["create_team", "add_state", "create_issue", "edit_issue", "move_issue"]
    reads := [("issue", "number"), ("issue", "title"), ("issue", "state")] }]

/-! ## Flow steps -/

def steps : List FlowStep := [
  { id := "change_column"
    question := "Which workflow column should the issue occupy?"
    flow := "change_issue"
    decisions := ["edit_issue_state", "edit_issue_state_category", "edit_issue_state_key",
        "edit_issue_state_name", "edit_issue_state_position"] }]

end Board

end Curvier
