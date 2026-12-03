import Tracker.Assignments

/-!
# Saved filters and filtered lists

Saved issue filters and the issue lists filtered by due date and by place in the hierarchy.
-/

open Memex Memex.KernelApp Memex.KernelAppStd Memex.DerivedTypes

namespace Curvier

/-! Expressions and checks that several commands share. -/

def emptySavedIssueFilterName : Check :=
  check "empty_saved_issue_filter_name" "Enter a name for the saved filter."
    (fieldIsNot "input.name" "")

def savedIssueFilterTeamWorkspace : Check :=
  check "saved_issue_filter_team_workspace" "Choose a team in this workspace." labelTeamAllowed

def savedIssueFilterTeamDeleted : Check :=
  check "saved_issue_filter_team_deleted" "Choose an active team." (neg (f "t.deleted"))

def savedIssueFilterWorkspace : Check :=
  check "saved_issue_filter_workspace" "Choose a saved filter in this workspace."
    (eq (f "s.root") (f "r.id"))

def savedIssueFilterOwner : Check :=
  check "saved_issue_filter_owner" "Choose a saved filter owned by this operator."
    (eq (f "s.owner_id") (f "input.owner_id"))

def savedIssueFilterDeleted : Check :=
  check "saved_issue_filter_deleted" "Choose an active saved filter." (neg (f "s.deleted"))

def staleSavedIssueFilterRevision : Check :=
  check "stale_saved_issue_filter_revision" "Reload the saved filter before changing it."
    (eq (f "s.revision") (f "input.expected_revision"))

namespace Filters

/-! ## Record types -/

def trackerSavedIssueFilter : RecordType where
  id := "tracker_saved_issue_filter"
  fields := [ref "root" "tracker_root", fld "owner_id" .uuid true, fld "name" .str true,
    fld "query" .text true, fld "revision" .int true, fld "deleted" .bool true,
    fld "created_at" .timestamp true, fld "updated_at" .timestamp true]

def types : List RecordType := [trackerSavedIssueFilter]

/-! ## Counts -/

def rollups : List RelationRollup := [
  rollup "tracker_item_subissue_parent_count" "tracker_item" "subissue_parent_count"
    "tracker_issue_node" "item" .count
    (filter := some (isSet (f "parent")))]

/-! ## Commands -/

def trackerCreateSavedIssueFilter : Command where
  name := "tracker_create_saved_issue_filter"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", param "owner_id" .uuid, param "name" .str,
    param "query" .text, refParam "team" "tracker_team" false]
  bindings := [bindInput "r" "tracker_root" "root",
    bindInput "t" "tracker_team" "team" (optional := true)]
  checks := [emptySavedIssueFilterName, savedIssueFilterTeamWorkspace, savedIssueFilterTeamDeleted]
  effects := [
    .create "s" "tracker_saved_issue_filter" [("root", f "r.id"), ("revision", int 1),
      ("deleted", .lit (.bool false)), ("created_at", f "now"), ("updated_at", f "now"),
      ("owner_id", f "input.owner_id"), ("name", f "input.name"), ("query", f "input.query")]]

def trackerUpdateSavedIssueFilter : Command where
  name := "tracker_update_saved_issue_filter"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", param "owner_id" .uuid,
    refParam "filter" "tracker_saved_issue_filter", param "expected_revision" .int,
    param "name" .str, param "query" .text, refParam "team" "tracker_team" false]
  bindings := [bindInput "r" "tracker_root" "root",
    bindInput "s" "tracker_saved_issue_filter" "filter",
    bindInput "t" "tracker_team" "team" (optional := true)]
  checks := [savedIssueFilterWorkspace, savedIssueFilterOwner, savedIssueFilterDeleted,
    staleSavedIssueFilterRevision, emptySavedIssueFilterName, savedIssueFilterTeamWorkspace,
    savedIssueFilterTeamDeleted]
  effects := [
    .update "s" [("updated_at", f "now"), ("revision", plus "s.revision" (int 1)),
      ("name", f "input.name"), ("query", f "input.query")]]

def trackerDeleteSavedIssueFilter : Command where
  name := "tracker_delete_saved_issue_filter"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", param "owner_id" .uuid,
    refParam "filter" "tracker_saved_issue_filter", param "expected_revision" .int]
  bindings := [bindInput "r" "tracker_root" "root",
    bindInput "s" "tracker_saved_issue_filter" "filter"]
  checks := [savedIssueFilterWorkspace, savedIssueFilterOwner, savedIssueFilterDeleted,
    staleSavedIssueFilterRevision]
  effects := [
    .update "s" [("updated_at", f "now"), ("revision", plus "s.revision" (int 1)),
      ("deleted", .lit (.bool true))]]

def commands : List Command := [
  trackerCreateSavedIssueFilter, trackerUpdateSavedIssueFilter, trackerDeleteSavedIssueFilter]

/-! ## Views -/

def trackerIssuesDueDateView : View where
  name := "tracker_issues_due_date"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (neg (f "member.deleted")) (fieldIs "member.kind" "issue")
  reason := str "issue due date"
  sort := [{ field := "due_day", missingLast := true }]

def trackerTeamIssuesDueDateView : View where
  name := "tracker_team_issues_due_date"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (neg (f "member.deleted")) (fieldIs "member.kind" "issue")
  reason := str "issue due date"
  sort := [{ field := "due_day", missingLast := true }]

def trackerIssuesDueDateSetView : View where
  name := "tracker_issues_due_date_set"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (isSet (f "member.due_day"))
  reason := str "issue due date"
  sort := [{ field := "due_day", missingLast := true }]

def trackerIssuesDueDateSetCreatedView : View where
  name := "tracker_issues_due_date_set_created"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (isSet (f "member.due_day"))
  reason := str "issue due date"
  sort := [{ field := "position" }]

def trackerIssuesDueDateSetUpdatedView : View where
  name := "tracker_issues_due_date_set_updated"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (isSet (f "member.due_day"))
  reason := str "issue due date"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerTeamIssuesDueDateSetView : View where
  name := "tracker_team_issues_due_date_set"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (isSet (f "member.due_day"))
  reason := str "issue due date"
  sort := [{ field := "due_day", missingLast := true }]

def trackerTeamIssuesDueDateSetCreatedView : View where
  name := "tracker_team_issues_due_date_set_created"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (isSet (f "member.due_day"))
  reason := str "issue due date"
  sort := [{ field := "position" }]

def trackerTeamIssuesDueDateSetUpdatedView : View where
  name := "tracker_team_issues_due_date_set_updated"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (isSet (f "member.due_day"))
  reason := str "issue due date"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerIssuesDueDateUnsetView : View where
  name := "tracker_issues_due_date_unset"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (neg (isSet (f "member.due_day")))
  reason := str "issue due date"
  sort := [{ field := "due_day", missingLast := true }]

def trackerIssuesDueDateUnsetCreatedView : View where
  name := "tracker_issues_due_date_unset_created"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (neg (isSet (f "member.due_day")))
  reason := str "issue due date"
  sort := [{ field := "position" }]

def trackerIssuesDueDateUnsetUpdatedView : View where
  name := "tracker_issues_due_date_unset_updated"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (neg (isSet (f "member.due_day")))
  reason := str "issue due date"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerTeamIssuesDueDateUnsetView : View where
  name := "tracker_team_issues_due_date_unset"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (neg (isSet (f "member.due_day")))
  reason := str "issue due date"
  sort := [{ field := "due_day", missingLast := true }]

def trackerTeamIssuesDueDateUnsetCreatedView : View where
  name := "tracker_team_issues_due_date_unset_created"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (neg (isSet (f "member.due_day")))
  reason := str "issue due date"
  sort := [{ field := "position" }]

def trackerTeamIssuesDueDateUnsetUpdatedView : View where
  name := "tracker_team_issues_due_date_unset_updated"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (neg (isSet (f "member.due_day")))
  reason := str "issue due date"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerIssuesTopLevelView : View where
  name := "tracker_issues_top_level"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (eq (f "member.subissue_parent_count") (int 0)) (.lit (.bool true)))
  reason := str "top level issue"
  sort := [{ field := "position" }]

def trackerIssuesTopLevelUpdatedView : View where
  name := "tracker_issues_top_level_updated"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (eq (f "member.subissue_parent_count") (int 0)) (.lit (.bool true)))
  reason := str "top level issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerIssuesTopLevelDueDateView : View where
  name := "tracker_issues_top_level_due_date"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (eq (f "member.subissue_parent_count") (int 0)) (.lit (.bool true)))
  reason := str "top level issue"
  sort := [{ field := "due_day", missingLast := true }]

def trackerIssuesTopLevelDueSetView : View where
  name := "tracker_issues_top_level_due_set"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (eq (f "member.subissue_parent_count") (int 0)) (isSet (f "member.due_day")))
  reason := str "top level issue"
  sort := [{ field := "position" }]

def trackerIssuesTopLevelDueSetUpdatedView : View where
  name := "tracker_issues_top_level_due_set_updated"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (eq (f "member.subissue_parent_count") (int 0)) (isSet (f "member.due_day")))
  reason := str "top level issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerIssuesTopLevelDueSetDueDateView : View where
  name := "tracker_issues_top_level_due_set_due_date"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (eq (f "member.subissue_parent_count") (int 0)) (isSet (f "member.due_day")))
  reason := str "top level issue"
  sort := [{ field := "due_day", missingLast := true }]

def trackerIssuesTopLevelDueUnsetView : View where
  name := "tracker_issues_top_level_due_unset"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (eq (f "member.subissue_parent_count") (int 0)) (neg (isSet (f "member.due_day"))))
  reason := str "top level issue"
  sort := [{ field := "position" }]

def trackerIssuesTopLevelDueUnsetUpdatedView : View where
  name := "tracker_issues_top_level_due_unset_updated"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (eq (f "member.subissue_parent_count") (int 0)) (neg (isSet (f "member.due_day"))))
  reason := str "top level issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerIssuesTopLevelDueUnsetDueDateView : View where
  name := "tracker_issues_top_level_due_unset_due_date"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (eq (f "member.subissue_parent_count") (int 0)) (neg (isSet (f "member.due_day"))))
  reason := str "top level issue"
  sort := [{ field := "due_day", missingLast := true }]

def trackerTeamIssuesTopLevelView : View where
  name := "tracker_team_issues_top_level"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (eq (f "member.subissue_parent_count") (int 0)) (.lit (.bool true)))
  reason := str "top level issue"
  sort := [{ field := "position" }]

def trackerTeamIssuesTopLevelUpdatedView : View where
  name := "tracker_team_issues_top_level_updated"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (eq (f "member.subissue_parent_count") (int 0)) (.lit (.bool true)))
  reason := str "top level issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerTeamIssuesTopLevelDueDateView : View where
  name := "tracker_team_issues_top_level_due_date"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (eq (f "member.subissue_parent_count") (int 0)) (.lit (.bool true)))
  reason := str "top level issue"
  sort := [{ field := "due_day", missingLast := true }]

def trackerTeamIssuesTopLevelDueSetView : View where
  name := "tracker_team_issues_top_level_due_set"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (eq (f "member.subissue_parent_count") (int 0)) (isSet (f "member.due_day")))
  reason := str "top level issue"
  sort := [{ field := "position" }]

def trackerTeamIssuesTopLevelDueSetUpdatedView : View where
  name := "tracker_team_issues_top_level_due_set_updated"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (eq (f "member.subissue_parent_count") (int 0)) (isSet (f "member.due_day")))
  reason := str "top level issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerTeamIssuesTopLevelDueSetDueDateView : View where
  name := "tracker_team_issues_top_level_due_set_due_date"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (eq (f "member.subissue_parent_count") (int 0)) (isSet (f "member.due_day")))
  reason := str "top level issue"
  sort := [{ field := "due_day", missingLast := true }]

def trackerTeamIssuesTopLevelDueUnsetView : View where
  name := "tracker_team_issues_top_level_due_unset"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (eq (f "member.subissue_parent_count") (int 0)) (neg (isSet (f "member.due_day"))))
  reason := str "top level issue"
  sort := [{ field := "position" }]

def trackerTeamIssuesTopLevelDueUnsetUpdatedView : View where
  name := "tracker_team_issues_top_level_due_unset_updated"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (eq (f "member.subissue_parent_count") (int 0)) (neg (isSet (f "member.due_day"))))
  reason := str "top level issue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerTeamIssuesTopLevelDueUnsetDueDateView : View where
  name := "tracker_team_issues_top_level_due_unset_due_date"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (eq (f "member.subissue_parent_count") (int 0)) (neg (isSet (f "member.due_day"))))
  reason := str "top level issue"
  sort := [{ field := "due_day", missingLast := true }]

def trackerIssuesSubissuesView : View where
  name := "tracker_issues_subissues"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (lt (int 0) (f "member.subissue_parent_count")) (.lit (.bool true)))
  reason := str "subissue"
  sort := [{ field := "position" }]

def trackerIssuesSubissuesUpdatedView : View where
  name := "tracker_issues_subissues_updated"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (lt (int 0) (f "member.subissue_parent_count")) (.lit (.bool true)))
  reason := str "subissue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerIssuesSubissuesDueDateView : View where
  name := "tracker_issues_subissues_due_date"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (lt (int 0) (f "member.subissue_parent_count")) (.lit (.bool true)))
  reason := str "subissue"
  sort := [{ field := "due_day", missingLast := true }]

def trackerIssuesSubissuesDueSetView : View where
  name := "tracker_issues_subissues_due_set"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (lt (int 0) (f "member.subissue_parent_count")) (isSet (f "member.due_day")))
  reason := str "subissue"
  sort := [{ field := "position" }]

def trackerIssuesSubissuesDueSetUpdatedView : View where
  name := "tracker_issues_subissues_due_set_updated"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (lt (int 0) (f "member.subissue_parent_count")) (isSet (f "member.due_day")))
  reason := str "subissue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerIssuesSubissuesDueSetDueDateView : View where
  name := "tracker_issues_subissues_due_set_due_date"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (lt (int 0) (f "member.subissue_parent_count")) (isSet (f "member.due_day")))
  reason := str "subissue"
  sort := [{ field := "due_day", missingLast := true }]

def trackerIssuesSubissuesDueUnsetView : View where
  name := "tracker_issues_subissues_due_unset"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (lt (int 0) (f "member.subissue_parent_count")) (neg (isSet (f "member.due_day"))))
  reason := str "subissue"
  sort := [{ field := "position" }]

def trackerIssuesSubissuesDueUnsetUpdatedView : View where
  name := "tracker_issues_subissues_due_unset_updated"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (lt (int 0) (f "member.subissue_parent_count")) (neg (isSet (f "member.due_day"))))
  reason := str "subissue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerIssuesSubissuesDueUnsetDueDateView : View where
  name := "tracker_issues_subissues_due_unset_due_date"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (lt (int 0) (f "member.subissue_parent_count")) (neg (isSet (f "member.due_day"))))
  reason := str "subissue"
  sort := [{ field := "due_day", missingLast := true }]

def trackerTeamIssuesSubissuesView : View where
  name := "tracker_team_issues_subissues"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (lt (int 0) (f "member.subissue_parent_count")) (.lit (.bool true)))
  reason := str "subissue"
  sort := [{ field := "position" }]

def trackerTeamIssuesSubissuesUpdatedView : View where
  name := "tracker_team_issues_subissues_updated"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (lt (int 0) (f "member.subissue_parent_count")) (.lit (.bool true)))
  reason := str "subissue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerTeamIssuesSubissuesDueDateView : View where
  name := "tracker_team_issues_subissues_due_date"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (lt (int 0) (f "member.subissue_parent_count")) (.lit (.bool true)))
  reason := str "subissue"
  sort := [{ field := "due_day", missingLast := true }]

def trackerTeamIssuesSubissuesDueSetView : View where
  name := "tracker_team_issues_subissues_due_set"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (lt (int 0) (f "member.subissue_parent_count")) (isSet (f "member.due_day")))
  reason := str "subissue"
  sort := [{ field := "position" }]

def trackerTeamIssuesSubissuesDueSetUpdatedView : View where
  name := "tracker_team_issues_subissues_due_set_updated"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (lt (int 0) (f "member.subissue_parent_count")) (isSet (f "member.due_day")))
  reason := str "subissue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerTeamIssuesSubissuesDueSetDueDateView : View where
  name := "tracker_team_issues_subissues_due_set_due_date"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (lt (int 0) (f "member.subissue_parent_count")) (isSet (f "member.due_day")))
  reason := str "subissue"
  sort := [{ field := "due_day", missingLast := true }]

def trackerTeamIssuesSubissuesDueUnsetView : View where
  name := "tracker_team_issues_subissues_due_unset"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (lt (int 0) (f "member.subissue_parent_count")) (neg (isSet (f "member.due_day"))))
  reason := str "subissue"
  sort := [{ field := "position" }]

def trackerTeamIssuesSubissuesDueUnsetUpdatedView : View where
  name := "tracker_team_issues_subissues_due_unset_updated"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (lt (int 0) (f "member.subissue_parent_count")) (neg (isSet (f "member.due_day"))))
  reason := str "subissue"
  sort := [{ field := "updated_at", descending := true },
    { field := "position", descending := true }]

def trackerTeamIssuesSubissuesDueUnsetDueDateView : View where
  name := "tracker_team_issues_subissues_due_unset_due_date"
  root := "tracker_team"
  member := "tracker_item"
  relation := "team"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "issue"))
    (both (lt (int 0) (f "member.subissue_parent_count")) (neg (isSet (f "member.due_day"))))
  reason := str "subissue"
  sort := [{ field := "due_day", missingLast := true }]

def trackerSavedIssueFiltersView : View where
  name := "tracker_saved_issue_filters"
  root := "tracker_root"
  member := "tracker_saved_issue_filter"
  relation := "root"
  select := neg (f "member.deleted")
  reason := str "saved issue filter"
  sort := [{ field := "created_at" }]

def views : List View := [
  trackerIssuesDueDateView, trackerTeamIssuesDueDateView, trackerIssuesDueDateSetView,
  trackerIssuesDueDateSetCreatedView, trackerIssuesDueDateSetUpdatedView,
  trackerTeamIssuesDueDateSetView, trackerTeamIssuesDueDateSetCreatedView,
  trackerTeamIssuesDueDateSetUpdatedView, trackerIssuesDueDateUnsetView,
  trackerIssuesDueDateUnsetCreatedView, trackerIssuesDueDateUnsetUpdatedView,
  trackerTeamIssuesDueDateUnsetView, trackerTeamIssuesDueDateUnsetCreatedView,
  trackerTeamIssuesDueDateUnsetUpdatedView, trackerIssuesTopLevelView,
  trackerIssuesTopLevelUpdatedView, trackerIssuesTopLevelDueDateView,
  trackerIssuesTopLevelDueSetView, trackerIssuesTopLevelDueSetUpdatedView,
  trackerIssuesTopLevelDueSetDueDateView, trackerIssuesTopLevelDueUnsetView,
  trackerIssuesTopLevelDueUnsetUpdatedView, trackerIssuesTopLevelDueUnsetDueDateView,
  trackerTeamIssuesTopLevelView, trackerTeamIssuesTopLevelUpdatedView,
  trackerTeamIssuesTopLevelDueDateView, trackerTeamIssuesTopLevelDueSetView,
  trackerTeamIssuesTopLevelDueSetUpdatedView, trackerTeamIssuesTopLevelDueSetDueDateView,
  trackerTeamIssuesTopLevelDueUnsetView, trackerTeamIssuesTopLevelDueUnsetUpdatedView,
  trackerTeamIssuesTopLevelDueUnsetDueDateView, trackerIssuesSubissuesView,
  trackerIssuesSubissuesUpdatedView, trackerIssuesSubissuesDueDateView,
  trackerIssuesSubissuesDueSetView, trackerIssuesSubissuesDueSetUpdatedView,
  trackerIssuesSubissuesDueSetDueDateView, trackerIssuesSubissuesDueUnsetView,
  trackerIssuesSubissuesDueUnsetUpdatedView, trackerIssuesSubissuesDueUnsetDueDateView,
  trackerTeamIssuesSubissuesView, trackerTeamIssuesSubissuesUpdatedView,
  trackerTeamIssuesSubissuesDueDateView, trackerTeamIssuesSubissuesDueSetView,
  trackerTeamIssuesSubissuesDueSetUpdatedView, trackerTeamIssuesSubissuesDueSetDueDateView,
  trackerTeamIssuesSubissuesDueUnsetView, trackerTeamIssuesSubissuesDueUnsetUpdatedView,
  trackerTeamIssuesSubissuesDueUnsetDueDateView, trackerSavedIssueFiltersView]

/-! ## Labels and purposes -/

def notes : List Note := [
  { subject := .view "tracker_issues_due_date"
    purpose := "Read active issues by earliest due date, followed by undated issues." },
  { subject := .view "tracker_team_issues_due_date"
    purpose := "Read active issues by earliest due date, followed by undated issues." },
  { subject := .view "tracker_issues_due_date_set"
    purpose := "Read active issues with a due date in the selected order." },
  { subject := .view "tracker_issues_due_date_set_created"
    purpose := "Read active issues with a due date in the selected order." },
  { subject := .view "tracker_issues_due_date_set_updated"
    purpose := "Read active issues with a due date in the selected order." },
  { subject := .view "tracker_team_issues_due_date_set"
    purpose := "Read active issues with a due date in the selected order." },
  { subject := .view "tracker_team_issues_due_date_set_created"
    purpose := "Read active issues with a due date in the selected order." },
  { subject := .view "tracker_team_issues_due_date_set_updated"
    purpose := "Read active issues with a due date in the selected order." },
  { subject := .view "tracker_issues_due_date_unset"
    purpose := "Read active issues with no due date in the selected order." },
  { subject := .view "tracker_issues_due_date_unset_created"
    purpose := "Read active issues with no due date in the selected order." },
  { subject := .view "tracker_issues_due_date_unset_updated"
    purpose := "Read active issues with no due date in the selected order." },
  { subject := .view "tracker_team_issues_due_date_unset"
    purpose := "Read active issues with no due date in the selected order." },
  { subject := .view "tracker_team_issues_due_date_unset_created"
    purpose := "Read active issues with no due date in the selected order." },
  { subject := .view "tracker_team_issues_due_date_unset_updated"
    purpose := "Read active issues with no due date in the selected order." },
  label (.field "tracker_item" "subissue_parent_count") "Issue parents" "issues",
  { subject := .total "tracker_item" "subissue_parent_count"
    purpose := "Count the parent link of an issue's hierarchy node." },
  { subject := .view "tracker_issues_top_level"
    purpose := "Read active top level issues matching the selected due date filter." },
  { subject := .view "tracker_issues_top_level_updated"
    purpose := "Read active top level issues matching the selected due date filter." },
  { subject := .view "tracker_issues_top_level_due_date"
    purpose := "Read active top level issues matching the selected due date filter." },
  { subject := .view "tracker_issues_top_level_due_set"
    purpose := "Read active top level issues matching the selected due date filter." },
  { subject := .view "tracker_issues_top_level_due_set_updated"
    purpose := "Read active top level issues matching the selected due date filter." },
  { subject := .view "tracker_issues_top_level_due_set_due_date"
    purpose := "Read active top level issues matching the selected due date filter." },
  { subject := .view "tracker_issues_top_level_due_unset"
    purpose := "Read active top level issues matching the selected due date filter." },
  { subject := .view "tracker_issues_top_level_due_unset_updated"
    purpose := "Read active top level issues matching the selected due date filter." },
  { subject := .view "tracker_issues_top_level_due_unset_due_date"
    purpose := "Read active top level issues matching the selected due date filter." },
  { subject := .view "tracker_team_issues_top_level"
    purpose := "Read active top level issues matching the selected due date filter." },
  { subject := .view "tracker_team_issues_top_level_updated"
    purpose := "Read active top level issues matching the selected due date filter." },
  { subject := .view "tracker_team_issues_top_level_due_date"
    purpose := "Read active top level issues matching the selected due date filter." },
  { subject := .view "tracker_team_issues_top_level_due_set"
    purpose := "Read active top level issues matching the selected due date filter." },
  { subject := .view "tracker_team_issues_top_level_due_set_updated"
    purpose := "Read active top level issues matching the selected due date filter." },
  { subject := .view "tracker_team_issues_top_level_due_set_due_date"
    purpose := "Read active top level issues matching the selected due date filter." },
  { subject := .view "tracker_team_issues_top_level_due_unset"
    purpose := "Read active top level issues matching the selected due date filter." },
  { subject := .view "tracker_team_issues_top_level_due_unset_updated"
    purpose := "Read active top level issues matching the selected due date filter." },
  { subject := .view "tracker_team_issues_top_level_due_unset_due_date"
    purpose := "Read active top level issues matching the selected due date filter." },
  { subject := .view "tracker_issues_subissues"
    purpose := "Read active subissues matching the selected due date filter." },
  { subject := .view "tracker_issues_subissues_updated"
    purpose := "Read active subissues matching the selected due date filter." },
  { subject := .view "tracker_issues_subissues_due_date"
    purpose := "Read active subissues matching the selected due date filter." },
  { subject := .view "tracker_issues_subissues_due_set"
    purpose := "Read active subissues matching the selected due date filter." },
  { subject := .view "tracker_issues_subissues_due_set_updated"
    purpose := "Read active subissues matching the selected due date filter." },
  { subject := .view "tracker_issues_subissues_due_set_due_date"
    purpose := "Read active subissues matching the selected due date filter." },
  { subject := .view "tracker_issues_subissues_due_unset"
    purpose := "Read active subissues matching the selected due date filter." },
  { subject := .view "tracker_issues_subissues_due_unset_updated"
    purpose := "Read active subissues matching the selected due date filter." },
  { subject := .view "tracker_issues_subissues_due_unset_due_date"
    purpose := "Read active subissues matching the selected due date filter." },
  { subject := .view "tracker_team_issues_subissues"
    purpose := "Read active subissues matching the selected due date filter." },
  { subject := .view "tracker_team_issues_subissues_updated"
    purpose := "Read active subissues matching the selected due date filter." },
  { subject := .view "tracker_team_issues_subissues_due_date"
    purpose := "Read active subissues matching the selected due date filter." },
  { subject := .view "tracker_team_issues_subissues_due_set"
    purpose := "Read active subissues matching the selected due date filter." },
  { subject := .view "tracker_team_issues_subissues_due_set_updated"
    purpose := "Read active subissues matching the selected due date filter." },
  { subject := .view "tracker_team_issues_subissues_due_set_due_date"
    purpose := "Read active subissues matching the selected due date filter." },
  { subject := .view "tracker_team_issues_subissues_due_unset"
    purpose := "Read active subissues matching the selected due date filter." },
  { subject := .view "tracker_team_issues_subissues_due_unset_updated"
    purpose := "Read active subissues matching the selected due date filter." },
  { subject := .view "tracker_team_issues_subissues_due_unset_due_date"
    purpose := "Read active subissues matching the selected due date filter." },
  label (.field "tracker_saved_issue_filter" "root") "Tracker workspace",
  label (.field "tracker_saved_issue_filter" "owner_id") "Saved filter owner",
  label (.field "tracker_saved_issue_filter" "name") "Saved filter name",
  label (.field "tracker_saved_issue_filter" "query") "Saved issue query",
  label (.field "tracker_saved_issue_filter" "revision") "Saved filter revision" "revisions",
  label (.field "tracker_saved_issue_filter" "deleted") "Deleted saved filter",
  label (.field "tracker_saved_issue_filter" "created_at") "Saved filter creation time",
  label (.field "tracker_saved_issue_filter" "updated_at") "Saved filter last change",
  label (.input "tracker_create_saved_issue_filter" "root") "Tracker workspace",
  label (.input "tracker_create_saved_issue_filter" "owner_id") "Saved filter owner",
  label (.input "tracker_create_saved_issue_filter" "name") "Saved filter name",
  label (.input "tracker_create_saved_issue_filter" "query") "Saved issue query",
  label (.input "tracker_create_saved_issue_filter" "team") "Optional team for the issue query",
  label (.input "tracker_update_saved_issue_filter" "root") "Tracker workspace",
  label (.input "tracker_update_saved_issue_filter" "owner_id") "Saved filter owner",
  label (.input "tracker_update_saved_issue_filter" "filter") "Saved issue filter",
  { subject := .input "tracker_update_saved_issue_filter" "expected_revision"
    label := "Last seen revision"
    unit := some "revisions" },
  label (.input "tracker_update_saved_issue_filter" "name") "Saved filter name",
  label (.input "tracker_update_saved_issue_filter" "query") "Saved issue query",
  label (.input "tracker_update_saved_issue_filter" "team") "Optional team for the issue query",
  label (.input "tracker_delete_saved_issue_filter" "root") "Tracker workspace",
  label (.input "tracker_delete_saved_issue_filter" "owner_id") "Saved filter owner",
  label (.input "tracker_delete_saved_issue_filter" "filter") "Saved issue filter",
  { subject := .input "tracker_delete_saved_issue_filter" "expected_revision"
    label := "Last seen revision"
    unit := some "revisions" },
  { subject := .view "tracker_saved_issue_filters"
    purpose := "Read the active saved issue filters for the preview workspace." },
  { subject := .command "tracker_create_saved_issue_filter"
    purpose := "Save an issue query for the preview operator." },
  { subject := .command "tracker_update_saved_issue_filter"
    purpose := "Change a saved issue filter at its current revision." },
  { subject := .command "tracker_delete_saved_issue_filter"
    purpose := "Remove a saved issue filter and retain its last revision." }]

end Filters

end Curvier
