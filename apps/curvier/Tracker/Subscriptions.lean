import Tracker.Trash

/-!
# Favorites, subscriptions and workflow archive

Favorite views, issue subscriptions, per-category workflow defaults, team creation dates and
archiving a workflow state together with its issues.
-/

open Memex Memex.KernelApp Memex.KernelAppStd Memex.DerivedTypes

namespace Curvier

/-! Expressions and checks that several commands share. -/

def favoriteViewDeleted : Check :=
  check "favorite_view_deleted" "Choose an active view." (neg (f "v.deleted"))

def workflowDefaultIncorrectTeam : Check :=
  check "workflow_default_incorrect_team" "Choose a state from this team." templateStateOnTeam

def workflowDefaultIsActive : Expr := either (neg (isSet (f "input.state"))) (f "s.active")

def workflowDefaultInactive : Check :=
  check "workflow_default_inactive" "Choose an active state." workflowDefaultIsActive

def workflowDefaultIsOrdinary : Expr := either (neg (isSet (f "input.state"))) (neg (f "s.system"))

def workflowDefaultSystem : Check :=
  check "workflow_default_system" "Choose an ordinary state." workflowDefaultIsOrdinary

def workflowStartedDefaultMatches : Expr :=
  either (neg (isSet (f "input.state"))) (fieldIs "s.category" "started")

def workflowCompletedDefaultMatches : Expr :=
  either (neg (isSet (f "input.state"))) (fieldIs "s.category" "completed")

def workflowCanceledDefaultMatches : Expr :=
  either (neg (isSet (f "input.state"))) (fieldIs "s.category" "canceled")

def workflowArchiveSourceTeam : Check :=
  check "workflow_archive_source_team" "Choose a state from this team." (eq (f "s.team") (f "t.id"))

def workflowArchiveSourceActive : Check :=
  check "workflow_archive_source_active" "Choose an active state." (f "s.active")

def workflowArchiveSourceSystem : Check :=
  check "workflow_archive_source_system" "Choose an ordinary state." (neg (f "s.system"))

def workflowReplacementInvalid : Check :=
  check "workflow_replacement_invalid" "Choose a different replacement state."
    (neg (eq (f "s.id") (f "p.id")))

def workflowReplacementTeam : Check :=
  check "workflow_replacement_team" "Choose a replacement from this team."
    (eq (f "p.team") (f "t.id"))

def workflowReplacementInactive : Check :=
  check "workflow_replacement_inactive" "Choose an active replacement." (f "p.active")

def workflowReplacementSystem : Check :=
  check "workflow_replacement_system" "Choose an ordinary replacement." (neg (f "p.system"))

def workflowArchiveMovePlanTeam : Check :=
  check "workflow_archive_move_plan_team" "Use the archive plan for this team."
    (eq (f "a.team") (f "t.id"))

def workflowArchiveMovePlanState : Check :=
  check "workflow_archive_move_plan_state" "Use the archive plan for this state."
    (eq (f "a.state") (f "s.id"))

def workflowArchiveMovePlanReplacement : Check :=
  check "workflow_archive_move_plan_replacement" "Use the planned replacement."
    (eq (f "a.replacement") (f "p.id"))

def workflowArchiveMovePlanComplete : Check :=
  check "workflow_archive_move_plan_complete" "Choose a pending archive plan."
    (neg (f "a.completed"))

def workflowArchiveWrongKind : Check :=
  check "workflow_archive_wrong_kind" "Choose an issue." (fieldIs "i.kind" "issue")

def workflowArchiveIssueWorkspace : Check :=
  check "workflow_archive_issue_workspace" "Choose an issue from this workspace."
    (eq (f "i.root") (f "r.id"))

def workflowArchiveIssueTeam : Check :=
  check "workflow_archive_issue_team" "Choose an issue from this team." (eq (f "i.team") (f "t.id"))

def workflowArchiveIssueChanged : Check :=
  check "workflow_archive_issue_changed" "Reload the issues in this workflow state."
    (eq (f "i.state") (f "s.id"))

def workflowArchivePlanComplete : Check :=
  check "workflow_archive_plan_complete" "Choose a pending archive plan." (neg (f "a.completed"))

def workflowArchivePlanTeam : Check :=
  check "workflow_archive_plan_team" "Use the archive plan for this team."
    (eq (f "a.team") (f "t.id"))

def workflowArchivePlanSource : Check :=
  check "workflow_archive_plan_source" "Use the archive plan for this state."
    (eq (f "a.state") (f "s.id"))

def workflowArchivePlanReplacement : Check :=
  check "workflow_archive_plan_replacement" "Use the planned replacement."
    (eq (f "a.replacement") (f "p.id"))

def workflowArchivePlanChanged : Check :=
  check "workflow_archive_plan_changed" "Retry the original archive request."
    (eq (f "a.workflow_revision") (f "t.workflow_revision"))

def workflowLastInCategory : Check :=
  check "workflow_last_in_category" "Keep another active ordinary state in this category."
    (neg (eq (f "w.id") (f "s.id")))

def workflowRemainingStateTeam : Check :=
  check "workflow_remaining_state_team" "Keep another state from this team."
    (eq (f "w.team") (f "t.id"))

def workflowRemainingStateCategory : Check :=
  check "workflow_remaining_state_category" "Keep another state from this category."
    (eq (f "w.category") (f "s.category"))

def workflowRemainingStateActive : Check :=
  check "workflow_remaining_state_active" "Keep another active state." (f "w.active")

def workflowRemainingStateOrdinary : Check :=
  check "workflow_remaining_state_ordinary" "Keep another ordinary state." (neg (f "w.system"))

def workflowArchiveNonempty : Check :=
  check "workflow_archive_nonempty" "Move the remaining issues before archiving this state."
    (eq (f "s.retained_issue_count") (int 0))

def archiveMatchesDefaultState : Expr := eq (f "t.default_state") (f "input.state")

def archiveInitialReplacement : Expr :=
  either (fieldIs "p.category" "backlog") (fieldIs "p.category" "unstarted")

def workflowDefaultState : Check :=
  check "workflow_default_state" "Choose a Backlog or Unstarted replacement for the default."
    (either (neg archiveMatchesDefaultState) archiveInitialReplacement)

def archiveMatchesDefaultStartedState : Expr := eq (f "t.default_started_state") (f "input.state")

def archiveMatchesDefaultCompletedState : Expr :=
  eq (f "t.default_completed_state") (f "input.state")

def archiveMatchesDefaultCanceledState : Expr := eq (f "t.default_canceled_state") (f "input.state")

namespace Subscriptions

/-! ## Record types -/

def trackerViewFavorite : RecordType where
  id := "tracker_view_favorite"
  fields := [ref "view" "tracker_shared_view", fld "owner_id" .uuid true, fld "favorite" .bool true,
    fld "revision" .int true, fld "updated_at" .timestamp true]
  uniques := [["owner_id", "view"]]
  queryable := ["owner_id", "view", "favorite"]

def trackerIssueSubscription : RecordType where
  id := "tracker_issue_subscription"
  fields := [ref "item" "tracker_item", fld "subscriber" .uuid true, fld "subscribed" .bool true,
    choice "reason" ["creator", "manual"], fld "updated_at" .timestamp true,
    fld "mention_revision" .int, fld "inherited_reason" .str, fld "commenter_revision" .int,
    fld "assignee_revision" .int]
  uniques := [["item", "subscriber"]]
  queryable := ["item", "subscriber", "subscribed"]

def trackerWorkflowArchiveRequest : RecordType where
  id := "tracker_workflow_archive_request"
  fields := [ref "team" "tracker_team", ref "state" "tracker_state",
    ref "replacement" "tracker_state", fld "request" .text true, fld "workflow_revision" .int true,
    fld "moved_count" .int true, fld "completed" .bool true, ref "witness" "tracker_state" false,
    fld "processed_count" .int]

def types : List RecordType := [
  trackerViewFavorite, trackerIssueSubscription, trackerWorkflowArchiveRequest]

/-! ## Counts -/

def rollups : List RelationRollup := [
  rollup "tracker_state_retained_issue_count" "tracker_state" "retained_issue_count" "tracker_item"
    "state" .count
    (filter := some (fieldIs "kind" "issue"))]

/-! ## Follow-on writes -/

def followOns : List FollowOn := [
  { id := "tracker_subscribe_issue_creator"
    typeID := "tracker_item"
    generation := 1
    condition := both (fieldIs "__derive_event" "create")
        (both (fieldIs "kind" "issue") (isSet (f "creator_id")))
    actions := [
        { id := "subscribe_creator"
          kind := .create
          typeID := "tracker_issue_subscription"
          generation := 1
          fields := [{ fieldID := "item", expression := f "__derive_record" },
              { fieldID := "subscriber", expression := f "creator_id" },
              { fieldID := "subscribed", expression := .lit (.bool true) },
              { fieldID := "reason", expression := str "creator" },
              { fieldID := "updated_at", expression := f "created_at" }] }] },
  { id := "tracker_subscribe_agent_issue_creator"
    typeID := "tracker_agent_activity"
    generation := 1
    condition := both (fieldIs "__derive_event" "create")
        (both (fieldIs "action" "created") (isSet (f "actor_id")))
    actions := [
        { id := "subscribe_creator"
          kind := .create
          typeID := "tracker_issue_subscription"
          generation := 1
          fields := [{ fieldID := "item", expression := f "item" },
              { fieldID := "subscriber", expression := f "actor_id" },
              { fieldID := "subscribed", expression := .lit (.bool true) },
              { fieldID := "reason", expression := str "creator" },
              { fieldID := "updated_at", expression := f "occurred_at" }] }] },
  { id := "tracker_project_team_created_at"
    typeID := "tracker_team_creation"
    generation := 1
    condition := fieldIsNot "__derive_event" "delete"
    actions := [
        { id := "project_team_created_at"
          kind := .update
          typeID := "tracker_team"
          generation := 1
          fields := [{ fieldID := "created_at", expression := f "created_at" }]
          targetField := some "team" }] }]

/-! ## Commands -/

def trackerCreateViewFavorite : Command where
  name := "tracker_create_view_favorite"
  roles := ["owner", "admin", "member"]
  params := [refParam "view" "tracker_shared_view", param "favorite" .bool]
  bindings := [bindInput "v" "tracker_shared_view" "view"]
  checks := [favoriteViewDeleted]
  effects := [
    .create "p" "tracker_view_favorite" [("view", f "v.id"), ("owner_id", f "actor"),
      ("favorite", f "input.favorite"), ("revision", int 1), ("updated_at", f "now")]]

def trackerUpdateViewFavorite : Command where
  name := "tracker_update_view_favorite"
  roles := ["owner", "admin", "member"]
  params := [refParam "preference" "tracker_view_favorite", param "favorite" .bool,
    param "expected_revision" .int]
  bindings := [bindInput "p" "tracker_view_favorite" "preference",
    bindField "v" "tracker_shared_view" "p" "view"]
  checks := [favoriteViewDeleted,
    check "favorite_wrong_owner" "Change your own view preference."
      (eq (f "p.owner_id") (f "actor")),
    check "favorite_revision_changed" "Reload your current view preference." favoriteVersionMatches,
    check "favorite_revision_exhausted" "This preference cannot accept another revision."
      favoriteVersionAvailable]
  effects := [
    .update "p" [("favorite", f "input.favorite"), ("revision", plus "p.revision" (int 1)),
      ("updated_at", f "now")]]

def trackerStartIssueSubscription : Command where
  name := "tracker_start_issue_subscription"
  roles := ["owner", "admin", "member"]
  params := [refParam "item" "tracker_item", param "subscribed" .bool]
  bindings := [bindInput "i" "tracker_item" "item"]
  checks := [notAnActiveIssue]
  effects := [
    .create "p" "tracker_issue_subscription" [("item", f "i.id"), ("subscriber", f "actor"),
      ("subscribed", f "input.subscribed"), ("reason", str "manual"), ("updated_at", f "now")]]

def trackerSetIssueSubscription : Command where
  name := "tracker_set_issue_subscription"
  roles := ["owner", "admin", "member"]
  params := [refParam "subscription" "tracker_issue_subscription", param "subscribed" .bool]
  bindings := [bindInput "p" "tracker_issue_subscription" "subscription",
    bindField "i" "tracker_item" "p" "item"]
  checks := [notAnActiveIssue,
    check "subscription_wrong_owner" "Change your own issue subscription."
      (eq (f "p.subscriber") (f "actor"))]
  effects := [
    .update "p" [("subscribed", f "input.subscribed"), ("reason", str "manual"),
      ("updated_at", f "now")]]

def trackerSetStartedDefault : Command where
  name := "tracker_set_started_default"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "team" "tracker_team",
    param "expected_revision" .int, refParam "state" "tracker_state" false]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "t" "tracker_team" "team",
    bindInput "s" "tracker_state" "state" (optional := true)]
  checks := [workflowWrongWorkspace, workflowTeamDeleted, workflowRevisionConflict,
    workflowRevisionExhausted, workflowDefaultIncorrectTeam, workflowDefaultInactive,
    workflowDefaultSystem,
    check "workflow_started_default_invalid" "Choose a state from the matching category."
      workflowStartedDefaultMatches,
    workflowArchiveInProgress]
  effects := [
    .update "t" [("default_started_state", f "s.id"),
      ("workflow_revision", plus "t.workflow_revision" (int 1))]]

def trackerSetCompletedDefault : Command where
  name := "tracker_set_completed_default"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "team" "tracker_team",
    param "expected_revision" .int, refParam "state" "tracker_state" false]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "t" "tracker_team" "team",
    bindInput "s" "tracker_state" "state" (optional := true)]
  checks := [workflowWrongWorkspace, workflowTeamDeleted, workflowRevisionConflict,
    workflowRevisionExhausted, workflowDefaultIncorrectTeam, workflowDefaultInactive,
    workflowDefaultSystem,
    check "workflow_completed_default_invalid" "Choose a state from the matching category."
      workflowCompletedDefaultMatches,
    workflowArchiveInProgress]
  effects := [
    .update "t" [("default_completed_state", f "s.id"),
      ("workflow_revision", plus "t.workflow_revision" (int 1))]]

def trackerSetCanceledDefault : Command where
  name := "tracker_set_canceled_default"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "team" "tracker_team",
    param "expected_revision" .int, refParam "state" "tracker_state" false]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "t" "tracker_team" "team",
    bindInput "s" "tracker_state" "state" (optional := true)]
  checks := [workflowWrongWorkspace, workflowTeamDeleted, workflowRevisionConflict,
    workflowRevisionExhausted, workflowDefaultIncorrectTeam, workflowDefaultInactive,
    workflowDefaultSystem,
    check "workflow_canceled_default_invalid" "Choose a state from the matching category."
      workflowCanceledDefaultMatches,
    workflowArchiveInProgress]
  effects := [
    .update "t" [("default_canceled_state", f "s.id"),
      ("workflow_revision", plus "t.workflow_revision" (int 1))]]

def trackerRestoreTeamCreatedAt : Command where
  name := "tracker_restore_team_created_at"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "team" "tracker_team",
    param "created_at" .timestamp]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "t" "tracker_team" "team"]
  checks := [
    check "wrong_team_date_workspace" "Choose a team in this workspace."
      (eq (f "t.root") (f "r.id")),
    check "team_date_already_recorded" "Choose a team whose creation date is missing."
      (neg (isSet (f "t.created_at")))]
  effects := [.update "t" [("created_at", f "input.created_at")]]

def trackerPlanWorkflowArchive : Command where
  name := "tracker_plan_workflow_archive"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "team" "tracker_team",
    refParam "state" "tracker_state", refParam "replacement" "tracker_state",
    param "expected_revision" .int, param "request" .text, param "moved_count" .int]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "t" "tracker_team" "team",
    bindInput "s" "tracker_state" "state", bindInput "p" "tracker_state" "replacement"]
  checks := [workflowWrongWorkspace, workflowTeamDeleted, workflowArchiveSourceTeam,
    workflowArchiveSourceActive, workflowArchiveSourceSystem, workflowReplacementInvalid,
    workflowReplacementTeam, workflowReplacementInactive, workflowReplacementSystem,
    workflowRevisionConflict,
    check "workflow_archive_issue_count_changed" "Reload the issues in this workflow state."
      (eq (f "s.issue_count") (f "input.moved_count")),
    workflowArchiveInProgress]
  effects := [
    .create "archive" "tracker_workflow_archive_request" [("team", f "t.id"), ("state", f "s.id"),
      ("replacement", f "p.id"), ("request", f "input.request"),
      ("workflow_revision", f "t.workflow_revision"), ("moved_count", f "input.moved_count"),
      ("completed", .lit (.bool false))]]

def trackerRepointWorkflowIssue : Command where
  name := "tracker_repoint_workflow_issue"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "team" "tracker_team",
    refParam "state" "tracker_state", refParam "replacement" "tracker_state",
    refParam "item" "tracker_item", refParam "archive" "tracker_workflow_archive_request"]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "t" "tracker_team" "team",
    bindInput "s" "tracker_state" "state", bindInput "p" "tracker_state" "replacement",
    bindInput "i" "tracker_item" "item", bindInput "a" "tracker_workflow_archive_request" "archive"]
  checks := [workflowWrongWorkspace, workflowTeamDeleted, workflowArchiveSourceTeam,
    workflowArchiveSourceActive, workflowArchiveSourceSystem, workflowReplacementInvalid,
    workflowReplacementTeam, workflowReplacementInactive, workflowReplacementSystem,
    workflowArchiveMovePlanTeam, workflowArchiveMovePlanState, workflowArchiveMovePlanReplacement,
    workflowArchiveMovePlanComplete, workflowArchiveWrongKind, workflowArchiveIssueWorkspace,
    workflowArchiveIssueTeam, workflowArchiveIssueChanged, workflowArchiveInProgress]
  effects := [
    .update "i" [("state", f "p.id"), ("status", f "p.status"),
      ("updated_at", .ite (f "i.deleted") (f "i.updated_at") (f "now"))]]

def trackerArchiveWorkflowState : Command where
  name := "tracker_archive_workflow_state"
  roles := ["owner"]
  params := [refParam "root" "tracker_root", refParam "team" "tracker_team",
    refParam "state" "tracker_state", refParam "replacement" "tracker_state",
    refParam "category_witness" "tracker_state",
    refParam "archive" "tracker_workflow_archive_request", param "expected_revision" .int]
  bindings := [bindInput "r" "tracker_root" "root", bindInput "t" "tracker_team" "team",
    bindInput "s" "tracker_state" "state", bindInput "p" "tracker_state" "replacement",
    bindInput "w" "tracker_state" "category_witness",
    bindInput "a" "tracker_workflow_archive_request" "archive"]
  checks := [workflowWrongWorkspace, workflowTeamDeleted, workflowArchiveSourceTeam,
    workflowArchiveSourceActive, workflowArchiveSourceSystem, workflowReplacementInvalid,
    workflowReplacementTeam, workflowReplacementInactive, workflowReplacementSystem,
    workflowRevisionConflict, workflowRevisionExhausted, workflowArchivePlanComplete,
    workflowArchivePlanTeam, workflowArchivePlanSource, workflowArchivePlanReplacement,
    workflowArchivePlanChanged, workflowLastInCategory, workflowRemainingStateTeam,
    workflowRemainingStateCategory, workflowRemainingStateActive, workflowRemainingStateOrdinary,
    workflowArchiveNonempty, workflowDefaultState, workflowArchiveInProgress]
  effects := [.update "s" [("active", .lit (.bool false)), ("replaced_by", f "p.id")],
    .update "t" [("workflow_revision", plus "t.workflow_revision" (int 1)),
      ("default_state", .ite archiveMatchesDefaultState (f "p.id") (f "t.default_state")),
      ("default_started_state", .ite
          (both archiveMatchesDefaultStartedState (eq (f "s.category") (f "p.category")))
          (f "p.id")
          (.ite archiveMatchesDefaultStartedState (.lit .none) (f "t.default_started_state"))),
      ("default_completed_state", .ite
          (both archiveMatchesDefaultCompletedState (eq (f "s.category") (f "p.category")))
          (f "p.id")
          (.ite archiveMatchesDefaultCompletedState (.lit .none) (f "t.default_completed_state"))),
      ("default_canceled_state", .ite
          (both archiveMatchesDefaultCanceledState (eq (f "s.category") (f "p.category")))
          (f "p.id")
          (.ite archiveMatchesDefaultCanceledState (.lit .none) (f "t.default_canceled_state")))],
    .update "a" [("completed", .lit (.bool true))]]

def commands : List Command := [
  trackerCreateViewFavorite, trackerUpdateViewFavorite, trackerStartIssueSubscription,
  trackerSetIssueSubscription, trackerSetStartedDefault, trackerSetCompletedDefault,
  trackerSetCanceledDefault, trackerRestoreTeamCreatedAt, trackerPlanWorkflowArchive,
  trackerRepointWorkflowIssue, trackerArchiveWorkflowState]

/-! ## Views -/

def trackerIssueSubscriptionsView : View where
  name := "tracker_issue_subscriptions"
  root := "tracker_item"
  member := "tracker_issue_subscription"
  relation := "item"
  reason := f "member.subscribed"
  sort := [{ field := "subscriber" }]

def trackerInitiativeFilterProjectsView : View where
  name := "tracker_initiative_filter_projects"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (both (neg (f "member.deleted")) (fieldIs "member.kind" "project"))
    (isSet (f "member.parent_id"))
  reason := str "project placement"
  sort := [{ field := "position" }]

def views : List View := [trackerIssueSubscriptionsView, trackerInitiativeFilterProjectsView]

/-! ## Conditions -/

def conditions : List Condition := [
  { id := "favorite_view_is_active"
    meaning := "Favorites refer to active shared views."
    holds := .expr (neg (f "v.deleted"))
    examples := [{ env := [("v.deleted", .bool false)], holds := true },
        { env := [("v.deleted", .bool true)], holds := false }]
    question := "Is this view active?" },
  { id := "favorite_is_owned"
    meaning := "Each member changes their own preference."
    holds := .expr (eq (f "p.owner_id") (f "actor"))
    examples := [
        { env := [("p.owner_id", .str "member"), ("actor", .str "member")], holds := true },
        { env := [("p.owner_id", .str "member"), ("actor", .str "other")], holds := false }]
    question := "Does this preference belong to the signed-in member?" },
  { id := "favorite_version_matches"
    meaning := "Confirm the latest version before changing it."
    holds := .expr favoriteVersionMatches
    examples := [
        { env := [("p.revision", .int 1), ("input.expected_revision", .int 1)], holds := true },
        { env := [("p.revision", .int 2), ("input.expected_revision", .int 1)], holds := false }]
    question := "Does the preference match the version the member saw?" },
  { id := "favorite_version_available"
    meaning := "The change needs a valid next version."
    holds := .expr favoriteVersionAvailable
    examples := [{ env := [("p.revision", .int 1)], holds := true },
        { env := [("p.revision", .int 9223372036854775807)], holds := false }]
    question := "Can the preference accept another revision?" },
  { id := "subscription_is_owned"
    meaning := "Only the subscriber can change their choice."
    holds := .expr (eq (f "p.subscriber") (f "actor"))
    examples := [
        { env := [("p.subscriber", .str "member"), ("actor", .str "member")], holds := true },
        { env := [("p.subscriber", .str "member"), ("actor", .str "other")], holds := false }]
    question := "Does this subscription belong to the signed-in member?" },
  { id := "workflow_default_in_team"
    meaning := "A selected default belongs to this team."
    holds := .expr templateStateOnTeam
    examples := [{ env := [], holds := true },
        { env := [("input.state", .str "state"), ("s.team", .str "other"), ("t.id", .str "team")]
          holds := false }]
    question := "Does the selected state belong to this team?" },
  { id := "workflow_default_is_active"
    meaning := "Archived states cannot be defaults."
    holds := .expr workflowDefaultIsActive
    examples := [{ env := [], holds := true },
        { env := [("input.state", .str "state"), ("s.active", .bool false)], holds := false }]
    question := "Is the selected state active?" },
  { id := "workflow_default_is_ordinary"
    meaning := "System states cannot be defaults."
    holds := .expr workflowDefaultIsOrdinary
    examples := [{ env := [], holds := true },
        { env := [("input.state", .str "state"), ("s.system", .bool true)], holds := false }]
    question := "Is the selected state an ordinary workflow state?" },
  { id := "workflow_started_default_matches"
    meaning := "A saved default matches its category."
    holds := .expr workflowStartedDefaultMatches
    examples := [{ env := [], holds := true },
        { env := [("input.state", .str "state"), ("s.category", .str "started")], holds := true },
        { env := [("input.state", .str "state"), ("s.category", .str "unstarted")], holds := false }]
    question := "Can the selected state become the default for this category?" },
  { id := "workflow_completed_default_matches"
    meaning := "A saved default matches its category."
    holds := .expr workflowCompletedDefaultMatches
    examples := [{ env := [], holds := true },
        { env := [("input.state", .str "state"), ("s.category", .str "completed")], holds := true },
        { env := [("input.state", .str "state"), ("s.category", .str "unstarted")], holds := false }]
    question := "Can the selected state become the default for this category?" },
  { id := "workflow_canceled_default_matches"
    meaning := "A saved default matches its category."
    holds := .expr workflowCanceledDefaultMatches
    examples := [{ env := [], holds := true },
        { env := [("input.state", .str "state"), ("s.category", .str "canceled")], holds := true },
        { env := [("input.state", .str "state"), ("s.category", .str "unstarted")], holds := false }]
    question := "Can the selected state become the default for this category?" },
  { id := "archive_deleted_issue"
    meaning := "The issue is already in Trash."
    holds := .expr (f "i.deleted")
    examples := [{ env := [("i.deleted", .bool true)], holds := true },
        { env := [("i.deleted", .bool false)], holds := false }]
    question := "Is the issue already in Trash?" },
  { id := "archive_matches_default_state"
    meaning := "The default matches only when its identifier is present and equals the state to archive."
    holds := .expr archiveMatchesDefaultState
    examples := [
        { env := [("t.default_state", .str "source"), ("input.state", .str "source")]
          holds := true },
        { env := [("t.default_state", .str "other"), ("input.state", .str "source")]
          holds := false }]
    question := "Does this default have the same identifier as the state to archive?" },
  { id := "archive_same_category"
    meaning := "Both states have the same category."
    holds := .expr (eq (f "s.category") (f "p.category"))
    examples := [
        { env := [("s.category", .str "started"), ("p.category", .str "started")], holds := true },
        { env := [("s.category", .str "started"), ("p.category", .str "completed")]
          holds := false }]
    question := "Is the replacement in the same category?" },
  { id := "archive_initial_replacement"
    meaning := "An initial state may be Backlog or Unstarted."
    holds := .expr archiveInitialReplacement
    examples := [{ env := [("p.category", .str "backlog")], holds := true },
        { env := [("p.category", .str "completed")], holds := false }]
    question := "Can the replacement be the initial state?" },
  { id := "archive_keeps_initial_state"
    meaning := "The workflow still has a valid initial state."
    holds := .any (.not (.cond "archive_matches_default_state"))
        (.cond "archive_initial_replacement")
    examples := [
        { env := [("t.default_state", .str "source"), ("input.state", .str "source"),
              ("p.category", .str "unstarted")]
          holds := true },
        { env := [("t.default_state", .str "source"), ("input.state", .str "source"),
              ("p.category", .str "completed")]
          holds := false }]
    question := "Will the workflow keep a valid initial state?" },
  { id := "archive_matches_default_started_state"
    meaning := "The default matches only when its identifier is present and equals the state to archive."
    holds := .expr archiveMatchesDefaultStartedState
    examples := [
        { env := [("t.default_started_state", .str "source"), ("input.state", .str "source")]
          holds := true },
        { env := [("t.default_started_state", .str "other"), ("input.state", .str "source")]
          holds := false }]
    question := "Does this default have the same identifier as the state to archive?" },
  { id := "archive_carries_default_started_state"
    meaning := "The category default moves to a replacement in the same category."
    holds := .all (.cond "archive_matches_default_started_state") (.cond "archive_same_category")
    examples := [
        { env := [("t.default_started_state", .str "source"), ("input.state", .str "source"),
              ("s.category", .str "started"), ("p.category", .str "started")]
          holds := true },
        { env := [("t.default_started_state", .str "source"), ("input.state", .str "source"),
              ("s.category", .str "started"), ("p.category", .str "completed")]
          holds := false }]
    question := "Does the replacement keep this category default?" },
  { id := "archive_matches_default_completed_state"
    meaning := "The default matches only when its identifier is present and equals the state to archive."
    holds := .expr archiveMatchesDefaultCompletedState
    examples := [
        { env := [("t.default_completed_state", .str "source"), ("input.state", .str "source")]
          holds := true },
        { env := [("t.default_completed_state", .str "other"), ("input.state", .str "source")]
          holds := false }]
    question := "Does this default have the same identifier as the state to archive?" },
  { id := "archive_carries_default_completed_state"
    meaning := "The category default moves to a replacement in the same category."
    holds := .all (.cond "archive_matches_default_completed_state") (.cond "archive_same_category")
    examples := [
        { env := [("t.default_completed_state", .str "source"), ("input.state", .str "source"),
              ("s.category", .str "started"), ("p.category", .str "started")]
          holds := true },
        { env := [("t.default_completed_state", .str "source"), ("input.state", .str "source"),
              ("s.category", .str "started"), ("p.category", .str "completed")]
          holds := false }]
    question := "Does the replacement keep this category default?" },
  { id := "archive_matches_default_canceled_state"
    meaning := "The default matches only when its identifier is present and equals the state to archive."
    holds := .expr archiveMatchesDefaultCanceledState
    examples := [
        { env := [("t.default_canceled_state", .str "source"), ("input.state", .str "source")]
          holds := true },
        { env := [("t.default_canceled_state", .str "other"), ("input.state", .str "source")]
          holds := false }]
    question := "Does this default have the same identifier as the state to archive?" },
  { id := "archive_carries_default_canceled_state"
    meaning := "The category default moves to a replacement in the same category."
    holds := .all (.cond "archive_matches_default_canceled_state") (.cond "archive_same_category")
    examples := [
        { env := [("t.default_canceled_state", .str "source"), ("input.state", .str "source"),
              ("s.category", .str "started"), ("p.category", .str "started")]
          holds := true },
        { env := [("t.default_canceled_state", .str "source"), ("input.state", .str "source"),
              ("s.category", .str "started"), ("p.category", .str "completed")]
          holds := false }]
    question := "Does the replacement keep this category default?" }]

/-! ## Decisions -/

def decisions : List AppDecision := [
  { id := "archive_touches_active_issue"
    question := "When was this issue last updated?"
    purpose := "Keep the last visible edit time on issues in Trash."
    command := "tracker_repoint_workflow_issue"
    decides := .value "i" "updated_at"
    outcomes := [
        { name := "Keep its time in Trash"
          when := .cond "archive_deleted_issue"
          value := some (f "i.updated_at") }]
    otherwise := { name := "Record the visible move time", value := some (f "now") } },
  { id := "archive_updates_initial_state"
    question := "Which state starts new issues after this archive?"
    purpose := "Use the replacement only when the default workflow state identifier equals the requested state to archive."
    command := "tracker_archive_workflow_state"
    decides := .value "t" "default_state"
    outcomes := [
        { name := "Use the replacement"
          when := .cond "archive_matches_default_state"
          value := some (f "p.id") }]
    otherwise := { name := "Keep the initial state", value := some (f "t.default_state") } },
  { id := "archive_update_default_started_state"
    question := "Which state should start in this category by default?"
    purpose := "Use the replacement when it stays in the category. Otherwise use the category fallback."
    command := "tracker_archive_workflow_state"
    decides := .value "t" "default_started_state"
    outcomes := [
        { name := "Use the replacement"
          when := .cond "archive_carries_default_started_state"
          value := some (f "p.id") },
        { name := "Use the category fallback"
          when := .cond "archive_matches_default_started_state"
          value := some (.lit .none) }]
    otherwise := { name := "Keep the existing default"
                   value := some (f "t.default_started_state") } },
  { id := "archive_update_default_completed_state"
    question := "Which state should start in this category by default?"
    purpose := "Use the replacement when it stays in the category. Otherwise use the category fallback."
    command := "tracker_archive_workflow_state"
    decides := .value "t" "default_completed_state"
    outcomes := [
        { name := "Use the replacement"
          when := .cond "archive_carries_default_completed_state"
          value := some (f "p.id") },
        { name := "Use the category fallback"
          when := .cond "archive_matches_default_completed_state"
          value := some (.lit .none) }]
    otherwise := { name := "Keep the existing default"
                   value := some (f "t.default_completed_state") } },
  { id := "archive_update_default_canceled_state"
    question := "Which state should start in this category by default?"
    purpose := "Use the replacement when it stays in the category. Otherwise use the category fallback."
    command := "tracker_archive_workflow_state"
    decides := .value "t" "default_canceled_state"
    outcomes := [
        { name := "Use the replacement"
          when := .cond "archive_carries_default_canceled_state"
          value := some (f "p.id") },
        { name := "Use the category fallback"
          when := .cond "archive_matches_default_canceled_state"
          value := some (.lit .none) }]
    otherwise := { name := "Keep the existing default"
                   value := some (f "t.default_canceled_state") } }]

/-! ## Labels and purposes -/

def notes : List Note := [
  label (.field "tracker_view_favorite" "view") "Shared issue view",
  label (.field "tracker_view_favorite" "owner_id") "Member with the preference",
  label (.field "tracker_view_favorite" "favorite") "In the member's favorites",
  label (.field "tracker_view_favorite" "revision") "Preference version" "revisions",
  label (.field "tracker_view_favorite" "updated_at") "Last preference change",
  label (.input "tracker_create_view_favorite" "view") "Shared issue view",
  label (.input "tracker_create_view_favorite" "favorite") "Include this view in favorites",
  label (.input "tracker_update_view_favorite" "preference") "Current favorite preference",
  label (.input "tracker_update_view_favorite" "favorite") "Include this view in favorites",
  { subject := .input "tracker_update_view_favorite" "expected_revision"
    label := "Last seen preference version"
    unit := some "revisions" },
  { subject := .command "tracker_create_view_favorite"
    purpose := "Create your preference for an active shared view." },
  { subject := .command "tracker_update_view_favorite"
    purpose := "Change your favorite using its last seen revision." },
  label (.field "tracker_issue_subscription" "item") "Subscribed issue",
  label (.field "tracker_issue_subscription" "subscriber") "Member with the subscription",
  label (.field "tracker_issue_subscription" "subscribed") "Issue subscription is active",
  label (.field "tracker_issue_subscription" "reason") "Why this subscription was saved",
  label (.field "tracker_issue_subscription" "updated_at") "Last subscription change",
  label (.input "tracker_start_issue_subscription" "item") "Issue",
  label (.input "tracker_start_issue_subscription" "subscribed") "Subscribe to this issue",
  label (.input "tracker_set_issue_subscription" "subscription") "Current issue subscription",
  label (.input "tracker_set_issue_subscription" "subscribed") "Subscribe to this issue",
  { subject := .command "tracker_start_issue_subscription"
    purpose := "Save your first subscription choice on an issue." },
  purpose (.command "tracker_set_issue_subscription") "Change your subscription to an issue.",
  { subject := .view "tracker_issue_subscriptions"
    purpose := "Read current subscriptions and opt-outs on an issue." },
  { subject := .view "tracker_initiative_filter_projects"
    purpose := "Read active projects that can place their issues in an initiative." },
  label (.field "tracker_team" "default_started_state") "started workflow default",
  label (.field "tracker_team" "default_completed_state") "completed workflow default",
  label (.field "tracker_team" "default_canceled_state") "canceled workflow default",
  { subject := .command "tracker_set_started_default"
    purpose := "Set an active category default or let the first state apply." },
  label (.input "tracker_set_started_default" "root") "Tracker workspace",
  label (.input "tracker_set_started_default" "team") "Optional team for the issue query",
  label (.input "tracker_set_started_default" "expected_revision") "Last seen revision" "revisions",
  label (.input "tracker_set_started_default" "state") "state",
  { subject := .command "tracker_set_completed_default"
    purpose := "Set an active category default or let the first state apply." },
  label (.input "tracker_set_completed_default" "root") "Tracker workspace",
  label (.input "tracker_set_completed_default" "team") "Optional team for the issue query",
  { subject := .input "tracker_set_completed_default" "expected_revision"
    label := "Last seen revision"
    unit := some "revisions" },
  label (.input "tracker_set_completed_default" "state") "state",
  { subject := .command "tracker_set_canceled_default"
    purpose := "Set an active category default or let the first state apply." },
  label (.input "tracker_set_canceled_default" "root") "Tracker workspace",
  label (.input "tracker_set_canceled_default" "team") "Optional team for the issue query",
  label (.input "tracker_set_canceled_default" "expected_revision") "Last seen revision" "revisions",
  label (.input "tracker_set_canceled_default" "state") "state",
  label (.field "tracker_team" "created_at") "Recorded team creation time",
  label (.input "tracker_restore_team_created_at" "root") "Workspace",
  label (.input "tracker_restore_team_created_at" "team") "Team",
  label (.input "tracker_restore_team_created_at" "created_at") "Original creation time",
  { subject := .command "tracker_restore_team_created_at"
    purpose := "Restore a retained team's recorded creation time." },
  label (.field "tracker_state" "retained_issue_count") "Retained issue count" "issues",
  label (.field "tracker_state" "replaced_by") "Replacement workflow state",
  label (.field "tracker_workflow_archive_request" "team") "Workflow team",
  label (.field "tracker_workflow_archive_request" "state") "Archived state",
  label (.field "tracker_workflow_archive_request" "replacement") "Replacement state",
  label (.field "tracker_workflow_archive_request" "request") "Exact archive request",
  { subject := .field "tracker_workflow_archive_request" "workflow_revision"
    label := "Original workflow revision"
    unit := some "revisions" },
  label (.field "tracker_workflow_archive_request" "moved_count") "Moved active issues" "issues",
  label (.field "tracker_workflow_archive_request" "completed") "Archive completed",
  { subject := .total "tracker_state" "retained_issue_count"
    purpose := "Count every retained issue before archiving its workflow state." },
  { subject := .command "tracker_plan_workflow_archive"
    purpose := "Record the exact requested move and archive for safe retries." },
  { subject := .command "tracker_repoint_workflow_issue"
    purpose := "Move an issue to the replacement while keeping its identity." },
  { subject := .command "tracker_archive_workflow_state"
    purpose := "Archive a state after its last issue has moved and keep its replacement." },
  label (.input "tracker_plan_workflow_archive" "root") "Workspace",
  label (.input "tracker_plan_workflow_archive" "team") "Team",
  label (.input "tracker_plan_workflow_archive" "state") "State to archive",
  label (.input "tracker_plan_workflow_archive" "replacement") "Replacement state",
  { subject := .input "tracker_plan_workflow_archive" "expected_revision"
    label := "Current workflow revision"
    unit := some "revisions" },
  label (.input "tracker_plan_workflow_archive" "request") "Exact archive request",
  { subject := .input "tracker_plan_workflow_archive" "moved_count"
    label := "Number of active issues to move"
    unit := some "issues" },
  label (.input "tracker_repoint_workflow_issue" "root") "Workspace",
  label (.input "tracker_repoint_workflow_issue" "team") "Team",
  label (.input "tracker_repoint_workflow_issue" "state") "State to archive",
  label (.input "tracker_repoint_workflow_issue" "replacement") "Replacement state",
  label (.input "tracker_repoint_workflow_issue" "item") "Issue",
  label (.input "tracker_repoint_workflow_issue" "archive") "Archive plan",
  label (.input "tracker_archive_workflow_state" "root") "Workspace",
  label (.input "tracker_archive_workflow_state" "team") "Team",
  label (.input "tracker_archive_workflow_state" "state") "State to archive",
  label (.input "tracker_archive_workflow_state" "replacement") "Replacement state",
  { subject := .input "tracker_archive_workflow_state" "category_witness"
    label := "Other active state in this category" },
  label (.input "tracker_archive_workflow_state" "archive") "Archive plan",
  { subject := .input "tracker_archive_workflow_state" "expected_revision"
    label := "Current workflow revision"
    unit := some "revisions" }]

/-! ## Flows -/

def flows : List Flow := [
  { id := "move_retained_workflow_issue"
    name := "Move a retained issue"
    sentence := "Preserve the issue and its prior update time when it is in Trash."
    main := false
    starts := .actor "tracker_member"
    ends := [.field "tracker_item" "state", .field "tracker_item" "updated_at"]
    decisions := ["archive_touches_active_issue"] },
  { id := "archive_workflow_defaults"
    name := "Retain valid workflow defaults"
    sentence := "Move defaults to an eligible replacement when their former state is archived."
    main := false
    starts := .actor "tracker_member"
    ends := [.field "tracker_team" "default_state", .field "tracker_team" "default_started_state",
        .field "tracker_team" "default_completed_state",
        .field "tracker_team" "default_canceled_state"]
    decisions := ["archive_updates_initial_state", "archive_update_default_started_state",
        "archive_update_default_completed_state", "archive_update_default_canceled_state"] }]

end Subscriptions

end Curvier
