import Tracker.Filters

/-!
# Planning items and filtered lists

Creating and editing initiatives, projects and milestones, editing a cycle's details,
restoring a deleted saved filter, and the issue lists by priority and status.
-/

open Memex Memex.KernelApp Memex.KernelAppStd Memex.DerivedTypes

namespace Curvier

/-! Expressions and checks that several commands share. -/

def emptyPlanningTitle : Check :=
  check "empty_title" "Enter a title for the planning item." (fieldIsNot "input.title" "")

def invalidPlanningPriority : Check :=
  check "invalid_priority" "Choose a planning item priority from zero through four." priorityRange

def planningCreateKind : Expr :=
  either (fieldIs "input.kind" "project")
    (either (fieldIs "input.kind" "milestone") (fieldIs "input.kind" "initiative"))

def planningProjectUnderInitiative : Expr :=
  both (fieldIs "input.kind" "project") (fieldIs "p.kind" "initiative")

def planningMilestoneUnderProject : Expr :=
  both (fieldIs "input.kind" "milestone") (fieldIs "p.kind" "project")

def planningParentKindMatches : Expr :=
  either planningProjectUnderInitiative planningMilestoneUnderProject

def planningCreateParentAllowed : Expr :=
  either (neg (isSet (f "input.parent"))) planningParentKindMatches

def planningCreateParentWorkspace : Expr :=
  either (neg (isSet (f "input.parent"))) (eq (f "p.root") (f "r.id"))

def planningEditKind : Expr :=
  either (fieldIs "i.kind" "project")
    (either (fieldIs "i.kind" "milestone") (fieldIs "i.kind" "initiative"))

def planningEditActiveItem : Expr := both (neg (f "i.deleted")) planningEditKind

def wrongCycleWorkspace : Check :=
  check "wrong_cycle_workspace" "Choose a cycle in this workspace." (eq (f "t.root") (f "r.id"))

def cycleClearName : Expr := eq (f "input.clear_name") (.lit (.bool true))

def cycleChooseOneNameAction : Expr := neg (both cycleClearName (isSet (f "input.name")))

def cycleDetailsSupplied : Expr :=
  either cycleClearName (either (isSet (f "input.name")) (isSet (f "input.description")))

namespace Planning

/-! ## Commands -/

def trackerCreatePlanningItem : Command where
  name := "tracker_create_planning_item"
  params := [refParam "root" "tracker_root", param "title" .str,
    param "description" .markdown false, param "priority" .int false, param "kind" .enum,
    param "status" .str false, refParam "parent" "tracker_item" false]
  bindings := [bindInput "r" "tracker_root" "root",
    bindInput "p" "tracker_item" "parent" (optional := true)]
  checks := [emptyPlanningTitle, invalidPlanningPriority, emptyStatus,
    check "invalid_planning_item_kind" "Choose a project, milestone, or initiative."
      planningCreateKind,
    check "invalid_planning_item_parent"
      "Choose an initiative for a project or a project for a milestone."
      planningCreateParentAllowed,
    check "wrong_planning_item_workspace" "Choose a parent in this workspace."
      planningCreateParentWorkspace,
    check "deleted_planning_item_parent" "Choose a parent that has not been deleted."
      (neg (f "p.deleted"))]
  effects := [.update "r" [("next_position", plus "r.next_position" (int 1))],
    .create "i" "tracker_item" [("root", f "r.id"), ("title", f "input.title"),
      ("description", .ite (isSet (f "input.description")) (f "input.description") (str "")),
      ("priority", .ite (isSet (f "input.priority")) (f "input.priority") (int 0)),
      ("position", f "r.next_position"), ("legacy_revision", int 1), ("metadata", str emptyObject),
      ("deleted", .lit (.bool false)), ("created_at", f "now"), ("updated_at", f "now"),
      ("kind", f "input.kind"),
      ("status", .ite (isSet (f "input.status")) (f "input.status") (str "backlog")),
      ("parent_id", f "p.id")]]

def trackerEditPlanningItem : Command where
  name := "tracker_edit_planning_item"
  params := [refParam "root" "tracker_root", refParam "item" "tracker_item",
    param "title" .str false, param "description" .markdown false, param "priority" .int false,
    param "status" .str false]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "i" "tracker_item" "item"]
  checks := [emptyPlanningTitle, invalidPlanningPriority, emptyStatus,
    check "not_an_active_planning_item" "Choose an active project, milestone, or initiative."
      planningEditActiveItem,
    check "wrong_planning_item_workspace" "Choose a planning item in this workspace."
      (eq (f "i.root") (f "r.id"))]
  effects := [
    .update "i" [("title", .ite (isSet (f "input.title")) (f "input.title") (f "i.title")),
      ("description", .ite (isSet (f "input.description")) (f "input.description")
          (f "i.description")),
      ("priority", .ite (isSet (f "input.priority")) (f "input.priority") (f "i.priority")),
      ("status", .ite (isSet (f "input.status")) (f "input.status") (f "i.status")),
      ("updated_at", f "now")]]

def trackerEditCycleDetails : Command where
  name := "tracker_edit_cycle_details"
  params := [refParam "root" "tracker_root", refParam "cycle" "tracker_cycle",
    param "name" .str false, param "clear_name" .bool false, param "description" .markdown false]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "c" "tracker_cycle" "cycle",
    bindField "t" "tracker_team" "c" "team"]
  checks := [deletedCycleTeam, wrongCycleWorkspace,
    check "empty_cycle_name" "Enter a cycle name or request to clear it."
      (fieldIsNot "input.name" ""),
    check "ambiguous_cycle_name" "Set or clear the cycle name." cycleChooseOneNameAction,
    check "empty_cycle_details_edit" "Change the cycle name or description." cycleDetailsSupplied]
  effects := [
    .update "c" [
      ("name", .ite cycleClearName (.lit .none)
          (.ite (isSet (f "input.name")) (f "input.name") (f "c.name"))),
      ("description", .ite (isSet (f "input.description")) (f "input.description")
          (f "c.description")),
      ("updated_at", f "now")]]

def trackerRestoreSavedIssueFilter : Command where
  name := "tracker_restore_saved_issue_filter"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", param "owner_id" .uuid,
    refParam "filter" "tracker_saved_issue_filter", param "expected_revision" .int]
  bindings := [bindInput "r" "tracker_root" "root",
    bindInput "s" "tracker_saved_issue_filter" "filter"]
  checks := [savedIssueFilterWorkspace, savedIssueFilterOwner,
    check "stale_saved_issue_filter_revision" "Reload the saved filter before restoring it."
      (eq (f "s.revision") (f "input.expected_revision")),
    check "saved_issue_filter_not_deleted" "Choose a removed saved filter." (f "s.deleted"),
    check "saved_issue_filter_revision_exhausted" "This filter cannot accept another revision."
      (lt (f "s.revision") (int 9223372036854775807))]
  effects := [
    .update "s" [("deleted", .lit (.bool false)), ("revision", plus "s.revision" (int 1)),
      ("updated_at", f "now")]]

def commands : List Command := [
  trackerCreatePlanningItem, trackerEditPlanningItem, trackerEditCycleDetails,
  trackerRestoreSavedIssueFilter]

/-! ## Views -/

def trackerIssuesPriority0View : View where
  name := "tracker_issues_priority_0"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 0))
  reason := str "matching issue"
  sort := [{ field := "position" }]

def trackerIssuesPriority0UpdatedView : View where
  name := "tracker_issues_priority_0_updated"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 0))
  reason := str "matching issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerIssuesPriority0DueDateView : View where
  name := "tracker_issues_priority_0_due_date"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 0))
  reason := str "matching issue"
  sort := [{ field := "due_day", missingLast := true }]

def trackerIssuesPriority1View : View where
  name := "tracker_issues_priority_1"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 1))
  reason := str "matching issue"
  sort := [{ field := "position" }]

def trackerIssuesPriority1UpdatedView : View where
  name := "tracker_issues_priority_1_updated"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 1))
  reason := str "matching issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerIssuesPriority1DueDateView : View where
  name := "tracker_issues_priority_1_due_date"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 1))
  reason := str "matching issue"
  sort := [{ field := "due_day", missingLast := true }]

def trackerIssuesPriority2View : View where
  name := "tracker_issues_priority_2"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 2))
  reason := str "matching issue"
  sort := [{ field := "position" }]

def trackerIssuesPriority2UpdatedView : View where
  name := "tracker_issues_priority_2_updated"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 2))
  reason := str "matching issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerIssuesPriority2DueDateView : View where
  name := "tracker_issues_priority_2_due_date"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 2))
  reason := str "matching issue"
  sort := [{ field := "due_day", missingLast := true }]

def trackerIssuesPriority3View : View where
  name := "tracker_issues_priority_3"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 3))
  reason := str "matching issue"
  sort := [{ field := "position" }]

def trackerIssuesPriority3UpdatedView : View where
  name := "tracker_issues_priority_3_updated"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 3))
  reason := str "matching issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerIssuesPriority3DueDateView : View where
  name := "tracker_issues_priority_3_due_date"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 3))
  reason := str "matching issue"
  sort := [{ field := "due_day", missingLast := true }]

def trackerIssuesPriority4View : View where
  name := "tracker_issues_priority_4"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 4))
  reason := str "matching issue"
  sort := [{ field := "position" }]

def trackerIssuesPriority4UpdatedView : View where
  name := "tracker_issues_priority_4_updated"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 4))
  reason := str "matching issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerIssuesPriority4DueDateView : View where
  name := "tracker_issues_priority_4_due_date"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 4))
  reason := str "matching issue"
  sort := [{ field := "due_day", missingLast := true }]

def trackerTeamIssuesPriority0View : View where
  name := "tracker_team_issues_priority_0"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 0))
  reason := str "matching issue"
  sort := [{ field := "position" }]

def trackerTeamIssuesPriority0UpdatedView : View where
  name := "tracker_team_issues_priority_0_updated"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 0))
  reason := str "matching issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerTeamIssuesPriority0DueDateView : View where
  name := "tracker_team_issues_priority_0_due_date"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 0))
  reason := str "matching issue"
  sort := [{ field := "due_day", missingLast := true }]

def trackerTeamIssuesPriority1View : View where
  name := "tracker_team_issues_priority_1"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 1))
  reason := str "matching issue"
  sort := [{ field := "position" }]

def trackerTeamIssuesPriority1UpdatedView : View where
  name := "tracker_team_issues_priority_1_updated"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 1))
  reason := str "matching issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerTeamIssuesPriority1DueDateView : View where
  name := "tracker_team_issues_priority_1_due_date"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 1))
  reason := str "matching issue"
  sort := [{ field := "due_day", missingLast := true }]

def trackerTeamIssuesPriority2View : View where
  name := "tracker_team_issues_priority_2"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 2))
  reason := str "matching issue"
  sort := [{ field := "position" }]

def trackerTeamIssuesPriority2UpdatedView : View where
  name := "tracker_team_issues_priority_2_updated"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 2))
  reason := str "matching issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerTeamIssuesPriority2DueDateView : View where
  name := "tracker_team_issues_priority_2_due_date"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 2))
  reason := str "matching issue"
  sort := [{ field := "due_day", missingLast := true }]

def trackerTeamIssuesPriority3View : View where
  name := "tracker_team_issues_priority_3"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 3))
  reason := str "matching issue"
  sort := [{ field := "position" }]

def trackerTeamIssuesPriority3UpdatedView : View where
  name := "tracker_team_issues_priority_3_updated"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 3))
  reason := str "matching issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerTeamIssuesPriority3DueDateView : View where
  name := "tracker_team_issues_priority_3_due_date"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 3))
  reason := str "matching issue"
  sort := [{ field := "due_day", missingLast := true }]

def trackerTeamIssuesPriority4View : View where
  name := "tracker_team_issues_priority_4"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 4))
  reason := str "matching issue"
  sort := [{ field := "position" }]

def trackerTeamIssuesPriority4UpdatedView : View where
  name := "tracker_team_issues_priority_4_updated"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 4))
  reason := str "matching issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerTeamIssuesPriority4DueDateView : View where
  name := "tracker_team_issues_priority_4_due_date"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (eq (f "member.priority") (int 4))
  reason := str "matching issue"
  sort := [{ field := "due_day", missingLast := true }]

def trackerTeamIssuesStatusBacklogView : View where
  name := "tracker_team_issues_status_backlog"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (fieldIs "member.status" "backlog")
  reason := str "matching issue"
  sort := [{ field := "position" }]

def trackerTeamIssuesStatusBacklogUpdatedView : View where
  name := "tracker_team_issues_status_backlog_updated"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (fieldIs "member.status" "backlog")
  reason := str "matching issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerTeamIssuesStatusTodoView : View where
  name := "tracker_team_issues_status_todo"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (fieldIs "member.status" "todo")
  reason := str "matching issue"
  sort := [{ field := "position" }]

def trackerTeamIssuesStatusTodoUpdatedView : View where
  name := "tracker_team_issues_status_todo_updated"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (fieldIs "member.status" "todo")
  reason := str "matching issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerTeamIssuesStatusInProgressView : View where
  name := "tracker_team_issues_status_in_progress"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (fieldIs "member.status" "in_progress")
  reason := str "matching issue"
  sort := [{ field := "position" }]

def trackerTeamIssuesStatusInProgressUpdatedView : View where
  name := "tracker_team_issues_status_in_progress_updated"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (fieldIs "member.status" "in_progress")
  reason := str "matching issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerTeamIssuesStatusInReviewView : View where
  name := "tracker_team_issues_status_in_review"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (fieldIs "member.status" "in_review")
  reason := str "matching issue"
  sort := [{ field := "position" }]

def trackerTeamIssuesStatusInReviewUpdatedView : View where
  name := "tracker_team_issues_status_in_review_updated"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (fieldIs "member.status" "in_review")
  reason := str "matching issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerTeamIssuesStatusDoneView : View where
  name := "tracker_team_issues_status_done"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (fieldIs "member.status" "done")
  reason := str "matching issue"
  sort := [{ field := "position" }]

def trackerTeamIssuesStatusDoneUpdatedView : View where
  name := "tracker_team_issues_status_done_updated"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (fieldIs "member.status" "done")
  reason := str "matching issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerTeamIssuesStatusCanceledView : View where
  name := "tracker_team_issues_status_canceled"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (fieldIs "member.status" "canceled")
  reason := str "matching issue"
  sort := [{ field := "position" }]

def trackerTeamIssuesStatusCanceledUpdatedView : View where
  name := "tracker_team_issues_status_canceled_updated"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (fieldIs "member.status" "canceled")
  reason := str "matching issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def views : List View := [
  trackerIssuesPriority0View, trackerIssuesPriority0UpdatedView, trackerIssuesPriority0DueDateView,
  trackerIssuesPriority1View, trackerIssuesPriority1UpdatedView, trackerIssuesPriority1DueDateView,
  trackerIssuesPriority2View, trackerIssuesPriority2UpdatedView, trackerIssuesPriority2DueDateView,
  trackerIssuesPriority3View, trackerIssuesPriority3UpdatedView, trackerIssuesPriority3DueDateView,
  trackerIssuesPriority4View, trackerIssuesPriority4UpdatedView, trackerIssuesPriority4DueDateView,
  trackerTeamIssuesPriority0View, trackerTeamIssuesPriority0UpdatedView,
  trackerTeamIssuesPriority0DueDateView, trackerTeamIssuesPriority1View,
  trackerTeamIssuesPriority1UpdatedView, trackerTeamIssuesPriority1DueDateView,
  trackerTeamIssuesPriority2View, trackerTeamIssuesPriority2UpdatedView,
  trackerTeamIssuesPriority2DueDateView, trackerTeamIssuesPriority3View,
  trackerTeamIssuesPriority3UpdatedView, trackerTeamIssuesPriority3DueDateView,
  trackerTeamIssuesPriority4View, trackerTeamIssuesPriority4UpdatedView,
  trackerTeamIssuesPriority4DueDateView, trackerTeamIssuesStatusBacklogView,
  trackerTeamIssuesStatusBacklogUpdatedView, trackerTeamIssuesStatusTodoView,
  trackerTeamIssuesStatusTodoUpdatedView, trackerTeamIssuesStatusInProgressView,
  trackerTeamIssuesStatusInProgressUpdatedView, trackerTeamIssuesStatusInReviewView,
  trackerTeamIssuesStatusInReviewUpdatedView, trackerTeamIssuesStatusDoneView,
  trackerTeamIssuesStatusDoneUpdatedView, trackerTeamIssuesStatusCanceledView,
  trackerTeamIssuesStatusCanceledUpdatedView]

/-! ## Conditions -/

def conditions : List Condition := [
  { id := "planning_create_kind"
    meaning := "The chosen type is a project, milestone, or initiative."
    holds := .expr planningCreateKind
    examples := [{ env := [("input.kind", .str "project")], holds := true },
        { env := [("input.kind", .str "issue")], holds := false }]
    question := "Is the chosen type a planning item?" },
  { id := "planning_project_under_initiative"
    meaning := "The new project is assigned to an initiative."
    holds := .expr planningProjectUnderInitiative
    examples := [
        { env := [("input.kind", .str "project"), ("p.kind", .str "initiative")], holds := true },
        { env := [], holds := false }]
    question := "Is this a project under an initiative?" },
  { id := "planning_milestone_under_project"
    meaning := "The new milestone is assigned to a project."
    holds := .expr planningMilestoneUnderProject
    examples := [
        { env := [("input.kind", .str "milestone"), ("p.kind", .str "project")], holds := true },
        { env := [], holds := false }]
    question := "Is this a milestone under a project?" },
  { id := "planning_parent_kind_matches"
    meaning := "A project may be under an initiative, and a milestone may be under a project."
    holds := .expr planningParentKindMatches
    examples := [
        { env := [("input.kind", .str "project"), ("p.kind", .str "initiative")], holds := true },
        { env := [("input.kind", .str "initiative"), ("p.kind", .str "project")], holds := false }]
    question := "Do the parent and child have compatible types?" },
  { id := "planning_create_parent_allowed"
    meaning := "A parent is optional, and a supplied parent must have a compatible type."
    holds := .expr planningCreateParentAllowed
    examples := [{ env := [], holds := true },
        { env := [("input.kind", .str "milestone"), ("input.parent", .str "parent"),
              ("p.kind", .str "initiative")]
          holds := false }]
    question := "Can the planning item use this parent?" },
  { id := "planning_create_parent_workspace"
    meaning := "The supplied parent belongs to the same workspace."
    holds := .expr planningCreateParentWorkspace
    examples := [{ env := [], holds := true },
        { env := [("input.parent", .str "parent"), ("p.root", .str "A"), ("r.id", .str "B")]
          holds := false }]
    question := "Is the optional parent in the workspace?" },
  { id := "planning_edit_kind"
    meaning := "The record is a project, milestone, or initiative."
    holds := .expr planningEditKind
    examples := [{ env := [("i.kind", .str "milestone")], holds := true },
        { env := [("i.kind", .str "issue")], holds := false }]
    question := "Is the selected record a planning item?" },
  { id := "planning_edit_active_item"
    meaning := "The record is an active project, milestone, or initiative."
    holds := .expr planningEditActiveItem
    examples := [
        { env := [("i.kind", .str "milestone"), ("i.deleted", .bool false)], holds := true },
        { env := [("i.kind", .str "milestone"), ("i.deleted", .bool true)], holds := false }]
    question := "Is the selected planning item active?" },
  { id := "cycle_clear_name"
    meaning := "The caller asked to remove the custom cycle name."
    holds := .expr cycleClearName
    examples := [{ env := [("input.clear_name", .bool true)], holds := true },
        { env := [], holds := false }]
    question := "Should the custom cycle name be cleared?" },
  { id := "cycle_choose_one_name_action"
    meaning := "A request may supply a new name or clear the name."
    holds := .expr cycleChooseOneNameAction
    examples := [{ env := [("input.name", .str "Spring cycle")], holds := true },
        { env := [("input.name", .str "Spring cycle"), ("input.clear_name", .bool true)]
          holds := false }]
    question := "Does the request choose a valid name action?" },
  { id := "cycle_details_supplied"
    meaning := "The request changes a name or description."
    holds := .expr cycleDetailsSupplied
    examples := [{ env := [("input.description", .str "")], holds := true },
        { env := [("input.clear_name", .bool false)], holds := false }]
    question := "Did the caller supply a cycle detail to change?" }]

/-! ## Decisions -/

def decisions : List AppDecision := [
  { id := "tracker_edit_planning_item_status"
    question := "Which planning item status should the issue store?"
    purpose := "Allow the caller to set the issue planning item status when supplied."
    command := "tracker_edit_planning_item"
    decides := .value "i" "status"
    outcomes := [
        { name := "Use supplied planning item status"
          when := .cond "status_supplied"
          value := some (f "input.status") }]
    otherwise := { name := "Keep the current status", value := some (f "i.status") } },
  { id := "edit_cycle_name"
    question := "Which custom name should the cycle store?"
    purpose := "Set or clear the custom name when the caller requests it."
    command := "tracker_edit_cycle_details"
    decides := .value "c" "name"
    outcomes := [
        { name := "Clear the custom name"
          when := .cond "cycle_clear_name"
          value := some (.lit .none) },
        { name := "Use the supplied name"
          when := .cond "name_supplied"
          value := some (f "input.name") }]
    otherwise := { name := "Keep the current name", value := some (f "c.name") } },
  { id := "edit_cycle_description"
    question := "Which description should the cycle store?"
    purpose := "Use the supplied description, including empty text, when it is present."
    command := "tracker_edit_cycle_details"
    decides := .value "c" "description"
    outcomes := [
        { name := "Use the supplied description"
          when := .cond "description_supplied"
          value := some (f "input.description") }]
    otherwise := { name := "Keep the current description", value := some (f "c.description") } }]

/-! ## Labels and purposes -/

def notes : List Note := [
  label (.input "tracker_create_planning_item" "root") "Tracker workspace",
  label (.input "tracker_create_planning_item" "title") "Planning item title",
  label (.input "tracker_create_planning_item" "description") "Planning item description",
  { subject := .input "tracker_create_planning_item" "priority"
    label := "Planning item priority"
    unit := some "priority levels" },
  label (.input "tracker_create_planning_item" "kind") "Planning item type",
  label (.input "tracker_create_planning_item" "status") "Planning item status",
  label (.input "tracker_create_planning_item" "parent") "Optional planning parent",
  label (.input "tracker_edit_planning_item" "root") "Tracker workspace",
  label (.input "tracker_edit_planning_item" "item") "Planning item",
  label (.input "tracker_edit_planning_item" "title") "Planning item title",
  label (.input "tracker_edit_planning_item" "description") "Planning item description",
  label (.input "tracker_edit_planning_item" "priority") "Planning item priority" "priority levels",
  label (.input "tracker_edit_planning_item" "status") "Planning item status",
  { subject := .command "tracker_create_planning_item"
    purpose := "Create a project, milestone, or initiative with its optional planning parent." },
  { subject := .command "tracker_edit_planning_item"
    purpose := "Save basic planning item changes while retaining its placement." },
  label (.input "tracker_edit_cycle_details" "root") "Tracker workspace",
  label (.input "tracker_edit_cycle_details" "cycle") "Cycle to edit",
  label (.input "tracker_edit_cycle_details" "name") "Custom cycle name",
  label (.input "tracker_edit_cycle_details" "clear_name") "Remove custom cycle name",
  label (.input "tracker_edit_cycle_details" "description") "Cycle description",
  purpose (.command "tracker_edit_cycle_details") "Edit the cycle name and description.",
  label (.input "tracker_restore_saved_issue_filter" "root") "Tracker workspace",
  label (.input "tracker_restore_saved_issue_filter" "owner_id") "Saved filter owner",
  label (.input "tracker_restore_saved_issue_filter" "filter") "Saved issue filter",
  { subject := .input "tracker_restore_saved_issue_filter" "expected_revision"
    label := "Last seen revision"
    unit := some "revisions" },
  { subject := .command "tracker_restore_saved_issue_filter"
    purpose := "Restore a removed saved issue filter with its original name and query." },
  { subject := .view "tracker_issues_priority_0"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_issues_priority_0_updated"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_issues_priority_0_due_date"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_issues_priority_1"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_issues_priority_1_updated"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_issues_priority_1_due_date"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_issues_priority_2"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_issues_priority_2_updated"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_issues_priority_2_due_date"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_issues_priority_3"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_issues_priority_3_updated"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_issues_priority_3_due_date"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_issues_priority_4"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_issues_priority_4_updated"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_issues_priority_4_due_date"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_priority_0"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_priority_0_updated"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_priority_0_due_date"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_priority_1"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_priority_1_updated"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_priority_1_due_date"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_priority_2"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_priority_2_updated"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_priority_2_due_date"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_priority_3"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_priority_3_updated"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_priority_3_due_date"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_priority_4"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_priority_4_updated"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_priority_4_due_date"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_status_backlog"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_status_backlog_updated"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_status_todo"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_status_todo_updated"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_status_in_progress"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_status_in_progress_updated"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_status_in_review"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_status_in_review_updated"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_status_done"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_status_done_updated"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_status_canceled"
    purpose := "Read active issues matching the selected status or priority." },
  { subject := .view "tracker_team_issues_status_canceled_updated"
    purpose := "Read active issues matching the selected status or priority." }]

/-! ## Flows -/

def flows : List Flow := [
  { id := "edit_planning_item"
    name := "Edit planning item"
    sentence := "Save changes to an initiative, project, or milestone."
    main := false
    starts := .actor "tracker_member"
    ends := [.field "tracker_item" "status"]
    decisions := ["tracker_edit_planning_item_status"] },
  { id := "edit_cycle_details"
    name := "Edit cycle details"
    sentence := "Save a cycle's name or description."
    main := false
    starts := .actor "tracker_member"
    ends := [.field "tracker_cycle" "name", .field "tracker_cycle" "description"]
    decisions := ["edit_cycle_name", "edit_cycle_description"] }]

end Planning

end Curvier
