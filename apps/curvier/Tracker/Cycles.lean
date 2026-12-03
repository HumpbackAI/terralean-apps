import Tracker.Reactions

/-!
# Due dates, cycles and sub-issues

Due dates, team cycle schedules, cycles and assigning issues to them, and the sub-issue tree.
-/

open Memex Memex.KernelApp Memex.KernelAppStd Memex.DerivedTypes

namespace Curvier

/-! Expressions and checks that several commands share. -/

def validDueDay : Expr :=
  both (atLeast (f "input.day") (-719162)) (neg (lt (int 2932896) (f "input.day")))

def invalidDueDay : Check :=
  check "invalid_due_day" "Choose a due date in the supported calendar range." validDueDay

def deletedCycleTeam : Check :=
  check "deleted_cycle_team" "This team has been deleted." (neg (f "t.deleted"))

def cycleSettingsWeekdayAllowed : Expr :=
  both (atLeast (f "input.start_day") 1) (neg (lt (int 7) (f "input.start_day")))

def invalidCycleWeekday : Check :=
  check "invalid_cycle_weekday" "Choose a weekday." cycleSettingsWeekdayAllowed

def cycleSettingsDurationAllowed : Expr :=
  both (atLeast (f "input.duration_weeks") 1) (neg (lt (int 8) (f "input.duration_weeks")))

def invalidCycleDuration : Check :=
  check "invalid_cycle_duration" "Choose a duration from one through eight weeks."
    cycleSettingsDurationAllowed

def cycleSettingsUpcomingAllowed : Expr :=
  both (atLeast (f "input.upcoming") 1) (neg (lt (int 6) (f "input.upcoming")))

def invalidCycleUpcoming : Check :=
  check "invalid_cycle_upcoming" "Choose one through six upcoming cycles."
    cycleSettingsUpcomingAllowed

def cycleSettingsAnchorAllowed : Expr :=
  both (atLeast (f "input.anchor_on") (-719162)) (neg (lt (int 2932896) (f "input.anchor_on")))

def invalidCycleAnchor : Check :=
  check "invalid_cycle_anchor" "Choose a first date in the supported calendar."
    cycleSettingsAnchorAllowed

def cycleAnchorMatchesWeekday : Expr :=
  eq (f "input.start_day")
    (.add (.mod (.sub (f "input.anchor_on") (int (-719162))) (int 7)) (int 1))

def wrongCycleWeekday : Check :=
  check "wrong_cycle_weekday" "The first date must fall on the selected weekday."
    cycleAnchorMatchesWeekday

def emptyCycleTimezone : Check :=
  check "empty_cycle_timezone" "Enter a time zone." (fieldIsNot "input.timezone" "")

def previousCycleTeamAllowed : Expr :=
  either (neg (isSet (f "input.previous"))) (eq (f "p.team") (f "t.id"))

def alignedCycleStart : Expr :=
  eq (.mod (.sub (f "input.starts_on") (f "s.anchor_on")) (.mul (f "s.duration_weeks") (int 7)))
    (int 0)

def cycleEndDayAllowed : Expr :=
  neg (lt (int 2932896) (plus "input.starts_on" (.mul (f "s.duration_weeks") (int 7))))

def cycleNeedsTeam : Check :=
  check "cycle_needs_team" "Choose a team for this issue before adding it to a cycle."
    (isSet (f "i.team"))

def cycleTargetTeamAllowed : Expr :=
  either (neg (isSet (f "input.cycle"))) (eq (f "c.team") (f "i.team"))

def wrongCycleTeam : Check :=
  check "wrong_cycle_team" "That cycle belongs to another team." cycleTargetTeamAllowed

def closedCycle : Check :=
  check "closed_cycle" "A completed cycle takes no issues." (neg (isSet (f "c.completed_at")))

def cycleTargetHasRoom : Expr :=
  either (neg (isSet (f "input.cycle"))) (lt (f "c.scope") (int 1000))

def cycleFull : Check :=
  check "cycle_full" "This cycle already holds the maximum number of issues." cycleTargetHasRoom

def cycleRolloverActive : Check :=
  check "cycle_rollover_active" "Resume the existing cycle rollover." (neg (isSet (f "c.rollover")))

def cycleChangeHasTarget : Expr := either (isSet (f "input.cycle")) (isSet (f "a.cycle"))

def subissueTreeMismatch : Check :=
  check "subissue_tree_mismatch" "Use the issue's workspace hierarchy."
    (eq (f "i.root") (f "g.root"))

def subissueTreeLoading : Check :=
  check "subissue_tree_loading" "Wait for the issue hierarchy to finish loading." (f "g.ready")

def activeSubissueParent : Expr := both (neg (f "pi.deleted")) (fieldIs "pi.kind" "issue")

def invalidSubissueParent : Check :=
  check "invalid_subissue_parent" "Choose an active parent issue." activeSubissueParent

def subissueTrackerMismatch : Check :=
  check "subissue_tracker_mismatch" "Choose a parent in the same tracker."
    (eq (f "i.root") (f "pi.root"))

def subissueTreeSealed : Check :=
  check "subissue_tree_sealed" "The imported hierarchy is already serving." (neg (f "g.ready"))

def seedIssueKind : Check :=
  check "seed_issue_kind" "The imported hierarchy must contain issues." (fieldIs "i.kind" "issue")

namespace Cycles

/-! ## Record types -/

def trackerDueDate : RecordType where
  id := "tracker_due_date"
  fields := [ref "item" "tracker_item", fld "item_id" .uuid true, fld "day" .int]
  uniques := [["item_id"]]
  queryable := ["item_id"]

def trackerDueDateReceipt : RecordType where
  id := "tracker_due_date_receipt"
  fields := [ref "item" "tracker_item", fld "data" .text true]

def trackerCycleSettings : RecordType where
  id := "tracker_cycle_settings"
  fields := [ref "team" "tracker_team", fld "team_id" .uuid true, fld "enabled" .bool true,
    fld "start_day" .int true, fld "duration_weeks" .int true, fld "timezone" .str true,
    fld "upcoming" .int true, fld "anchor_on" .int true, fld "created_at" .timestamp true,
    fld "updated_at" .timestamp true]
  uniques := [["team_id"]]
  queryable := ["team_id"]

def trackerCycle : RecordType where
  id := "tracker_cycle"
  fields := [ref "team" "tracker_team", fld "team_id" .uuid true, fld "number" .int true,
    fld "name" .str, fld "description" .markdown true, fld "starts_on" .int true,
    fld "ends_on" .int true, fld "timezone" .str true, fld "starts_at" .timestamp true,
    fld "ends_at" .timestamp true, fld "completed_at" .timestamp, fld "scope" .int true,
    fld "created_at" .timestamp true, fld "updated_at" .timestamp true,
    fld "active_scope" .int true, fld "done_scope" .int true, fld "canceled_scope" .int true,
    ref "rollover" "tracker_cycle_rollover" false]
  uniques := [["team_id", "number"]]
  queryable := ["team_id", "number", "completed_at", "ends_at", "starts_at", "name"]

def trackerCycleAssignment : RecordType where
  id := "tracker_cycle_assignment"
  fields := [ref "item" "tracker_item", fld "item_id" .uuid true, ref "team" "tracker_team",
    ref "cycle" "tracker_cycle" false, fld "cycle_id" .uuid, fld "position" .int true,
    fld "updated_at" .timestamp true]
  uniques := [["item_id"]]
  queryable := ["item_id", "cycle_id", "position"]

def trackerCycleScheduleReceipt : RecordType where
  id := "tracker_cycle_schedule_receipt"
  fields := [ref "team" "tracker_team", fld "data" .text true]

def trackerIssueTree : RecordType where
  id := "tracker_issue_tree"
  fields := [ref "root" "tracker_root", fld "tick" .int true, fld "ready" .bool true,
    fld "parent_filter_tick" .int]
  uniques := [["root"]]

def trackerIssueNode : RecordType where
  id := "tracker_issue_node"
  fields := [ref "item" "tracker_item", fld "item_id" .uuid true, fld "parent" .uuid,
    fld "base_revision" .int true]
  containment := some { hierarchy := "tracker_subissues"
                        parents := ["tracker_issue_node"]
                        root := true }
  uniques := [["item_id"]]
  queryable := ["item_id", "parent"]

def trackerSubissueReceipt : RecordType where
  id := "tracker_subissue_receipt"
  fields := [ref "item" "tracker_item", fld "data" .text true]

def types : List RecordType := [
  trackerDueDate, trackerDueDateReceipt, trackerCycleSettings, trackerCycle,
  trackerCycleAssignment, trackerCycleScheduleReceipt, trackerIssueTree, trackerIssueNode,
  trackerSubissueReceipt]

/-! ## Counts -/

def rollups : List RelationRollup := [
  rollup "tracker_cycle_scope" "tracker_cycle" "scope" "tracker_cycle_assignment" "cycle" .count]

/-! ## Follow-on writes -/

def followOns : List FollowOn := [
  { id := "tracker_project_due_day"
    typeID := "tracker_due_date"
    generation := 1
    condition := fieldIsNot "__derive_event" "delete"
    actions := [
        { id := "project_due_day"
          kind := .update
          typeID := "tracker_item"
          generation := 1
          fields := [{ fieldID := "due_day", expression := f "day" }]
          targetField := some "item" }] }]

/-! ## Commands -/

def trackerCreateDueDate : Command where
  name := "tracker_create_due_date"
  params := [refParam "item" "tracker_item", param "day" .int]
  bindings := [bindInput "i" "tracker_item" "item"]
  checks := [notAnActiveIssue, invalidDueDay]
  effects := [
    .create "d" "tracker_due_date" [("item", f "i.id"), ("item_id", f "i.id"),
      ("day", f "input.day")]]

def trackerChangeDueDate : Command where
  name := "tracker_change_due_date"
  params := [refParam "date" "tracker_due_date", param "day" .int false]
  bindings := [bindInput "d" "tracker_due_date" "date", bindField "i" "tracker_item" "d" "item"]
  checks := [notAnActiveIssue, invalidDueDay]
  effects := [.update "d" [("day", f "input.day")]]

def trackerRecordDueDateReceipt : Command where
  name := "tracker_record_due_date_receipt"
  params := [refParam "item" "tracker_item", param "data" .text]
  bindings := [bindInput "i" "tracker_item" "item"]
  checks := [notAnActiveIssue]
  effects := [
    .create "receipt" "tracker_due_date_receipt" [("item", f "i.id"), ("data", f "input.data")]]

def trackerCreateCycleSettings : Command where
  name := "tracker_create_cycle_settings"
  params := [refParam "team" "tracker_team", param "enabled" .bool, param "start_day" .int,
    param "duration_weeks" .int, param "timezone" .str, param "upcoming" .int,
    param "anchor_on" .int]
  bindings := [bindInput "t" "tracker_team" "team"]
  checks := [deletedCycleTeam, invalidCycleWeekday, invalidCycleDuration, invalidCycleUpcoming,
    invalidCycleAnchor, wrongCycleWeekday, emptyCycleTimezone]
  effects := [
    .create "s" "tracker_cycle_settings" [("team", f "t.id"), ("team_id", f "t.id"),
      ("created_at", f "now"), ("enabled", f "input.enabled"), ("start_day", f "input.start_day"),
      ("duration_weeks", f "input.duration_weeks"), ("timezone", f "input.timezone"),
      ("upcoming", f "input.upcoming"), ("anchor_on", f "input.anchor_on"), ("updated_at", f "now")]]

def trackerEditCycleSettings : Command where
  name := "tracker_edit_cycle_settings"
  params := [refParam "settings" "tracker_cycle_settings", param "enabled" .bool,
    param "start_day" .int, param "duration_weeks" .int, param "timezone" .str,
    param "upcoming" .int, param "anchor_on" .int]
  bindings := [bindInput "s" "tracker_cycle_settings" "settings",
    bindField "t" "tracker_team" "s" "team"]
  checks := [deletedCycleTeam, invalidCycleWeekday, invalidCycleDuration, invalidCycleUpcoming,
    invalidCycleAnchor, wrongCycleWeekday, emptyCycleTimezone]
  effects := [
    .update "s" [("enabled", f "input.enabled"), ("start_day", f "input.start_day"),
      ("duration_weeks", f "input.duration_weeks"), ("timezone", f "input.timezone"),
      ("upcoming", f "input.upcoming"), ("anchor_on", f "input.anchor_on"), ("updated_at", f "now")]]

def trackerCreateCycle : Command where
  name := "tracker_create_cycle"
  params := [refParam "settings" "tracker_cycle_settings",
    refParam "previous" "tracker_cycle" false, param "starts_on" .int, param "starts_at" .timestamp,
    param "ends_at" .timestamp]
  bindings := [bindInput "s" "tracker_cycle_settings" "settings",
    bindField "t" "tracker_team" "s" "team",
    bindInput "p" "tracker_cycle" "previous" (optional := true)]
  checks := [deletedCycleTeam,
    check "cycles_disabled" "Enable the team's cycle schedule before creating a cycle."
      (f "s.enabled"),
    check "wrong_previous_cycle_team" "The previous cycle must belong to this team."
      previousCycleTeamAllowed,
    check "cycle_number_exhausted" "This team has no more cycle numbers."
      (neg (lt (int 2147483646) (f "p.number"))),
    check "cycle_before_anchor" "Start the cycle on or after the schedule's first date."
      (neg (lt (f "input.starts_on") (f "s.anchor_on"))),
    check "cycle_off_schedule" "Start the cycle on the team's schedule grid." alignedCycleStart,
    check "invalid_cycle_end_date" "The cycle ends outside the supported calendar."
      cycleEndDayAllowed,
    check "overlapping_cycle_dates" "The cycle's dates overlap the previous cycle."
      (neg (lt (f "input.starts_on") (f "p.ends_on"))),
    check "overlapping_cycle_instants" "The cycle's time window overlaps the previous cycle."
      (neg (lt (f "input.starts_at") (f "p.ends_at"))),
    check "invalid_cycle_instants" "The cycle must end after it starts."
      (lt (f "input.starts_at") (f "input.ends_at"))]
  effects := [
    .create "c" "tracker_cycle" [("team", f "t.id"), ("team_id", f "t.id"),
      ("number", .ite (isSet (f "input.previous")) (plus "p.number" (int 1)) (int 1)),
      ("ends_on", plus "input.starts_on" (.mul (f "s.duration_weeks") (int 7))),
      ("timezone", f "s.timezone"), ("description", str ""), ("created_at", f "now"),
      ("updated_at", f "now"), ("starts_on", f "input.starts_on"),
      ("starts_at", f "input.starts_at"), ("ends_at", f "input.ends_at")]]

def trackerAssignCycle : Command where
  name := "tracker_assign_cycle"
  params := [refParam "item" "tracker_item", refParam "cycle" "tracker_cycle"]
  bindings := [bindInput "i" "tracker_item" "item",
    bindField "t" "tracker_team" "i" "team" (optional := true),
    bindInput "c" "tracker_cycle" "cycle"]
  checks := [notAnActiveIssue, deletedCycleTeam, cycleNeedsTeam, wrongCycleTeam, closedCycle,
    cycleFull, cycleRolloverActive]
  effects := [
    .create "a" "tracker_cycle_assignment" [("item", f "i.id"), ("item_id", f "i.id"),
      ("team", f "t.id"), ("position", f "i.position"), ("cycle", f "c.id"), ("cycle_id", f "c.id"),
      ("updated_at", f "now")]]

def trackerChangeCycleAssignment : Command where
  name := "tracker_change_cycle_assignment"
  params := [refParam "assignment" "tracker_cycle_assignment",
    refParam "cycle" "tracker_cycle" false]
  bindings := [bindInput "a" "tracker_cycle_assignment" "assignment",
    bindField "i" "tracker_item" "a" "item",
    bindField "t" "tracker_team" "i" "team" (optional := true),
    bindInput "c" "tracker_cycle" "cycle" (optional := true)]
  checks := [notAnActiveIssue, deletedCycleTeam, cycleNeedsTeam, wrongCycleTeam, closedCycle,
    cycleFull,
    check "wrong_assignment_team" "That assignment belongs to another team."
      (eq (f "a.team") (f "t.id")),
    check "unchanged_cycle" "The issue is already in that cycle."
      (neg (eq (f "a.cycle") (f "c.id"))),
    check "empty_cycle_assignment" "The issue is not in a cycle." cycleChangeHasTarget,
    cycleRolloverActive]
  effects := [.update "a" [("cycle", f "c.id"), ("cycle_id", f "c.id"), ("updated_at", f "now")]]

def trackerRecordCycleScheduleReceipt : Command where
  name := "tracker_record_cycle_schedule_receipt"
  params := [refParam "team" "tracker_team", param "data" .text]
  bindings := [bindInput "t" "tracker_team" "team"]
  checks := [deletedCycleTeam]
  effects := [
    .create "receipt" "tracker_cycle_schedule_receipt" [("team", f "t.id"),
      ("data", f "input.data")]]

def trackerSyncDueDay : Command where
  name := "tracker_sync_due_day"
  params := [refParam "date" "tracker_due_date"]
  bindings := [bindInput "d" "tracker_due_date" "date", bindField "i" "tracker_item" "d" "item"]
  checks := [notAnActiveIssue]
  effects := [.update "i" [("due_day", f "d.day")]]

def trackerRegisterIssueNode : Command where
  name := "tracker_register_issue_node"
  params := [refParam "item" "tracker_item", refParam "tree" "tracker_issue_tree"]
  bindings := [bindInput "i" "tracker_item" "item", bindInput "g" "tracker_issue_tree" "tree"]
  checks := [notAnActiveIssue, subissueTreeMismatch, subissueTreeLoading]
  effects := [
    .create "n" "tracker_issue_node" [("item", f "i.id"), ("item_id", f "i.id"),
      ("base_revision", int 0)],
    .update "g" [("tick", plus "g.tick" (int 1))]]

def trackerAttachNewIssueNode : Command where
  name := "tracker_attach_new_issue_node"
  params := [refParam "item" "tracker_item", refParam "tree" "tracker_issue_tree",
    refParam "parent" "tracker_issue_node"]
  bindings := [bindInput "i" "tracker_item" "item", bindInput "g" "tracker_issue_tree" "tree",
    bindInput "p" "tracker_issue_node" "parent", bindField "pi" "tracker_item" "p" "item"]
  checks := [notAnActiveIssue, subissueTreeMismatch, subissueTreeLoading, invalidSubissueParent,
    subissueTrackerMismatch]
  effects := [
    .create "n" "tracker_issue_node" [("item", f "i.id"), ("item_id", f "i.id"),
      ("base_revision", int 1), ("parent", f "p.id")],
    .update "g" [("tick", plus "g.tick" (int 1))]]

def trackerReparentIssueNode : Command where
  name := "tracker_reparent_issue_node"
  params := [refParam "node" "tracker_issue_node", refParam "tree" "tracker_issue_tree",
    refParam "parent" "tracker_issue_node"]
  bindings := [bindInput "n" "tracker_issue_node" "node", bindField "i" "tracker_item" "n" "item",
    bindInput "g" "tracker_issue_tree" "tree", bindInput "p" "tracker_issue_node" "parent",
    bindField "pi" "tracker_item" "p" "item"]
  checks := [notAnActiveIssue, subissueTreeMismatch, subissueTreeLoading, invalidSubissueParent,
    subissueTrackerMismatch]
  effects := [.move "n" "parent" (f "p.id"), .update "g" [("tick", plus "g.tick" (int 1))]]

def trackerDetachIssueNode : Command where
  name := "tracker_detach_issue_node"
  params := [refParam "node" "tracker_issue_node", refParam "tree" "tracker_issue_tree"]
  bindings := [bindInput "n" "tracker_issue_node" "node", bindField "i" "tracker_item" "n" "item",
    bindInput "g" "tracker_issue_tree" "tree"]
  checks := [notAnActiveIssue, subissueTreeMismatch, subissueTreeLoading]
  effects := [.move "n" "parent" (.lit .none), .update "g" [("tick", plus "g.tick" (int 1))]]

def trackerRecordSubissueReceipt : Command where
  name := "tracker_record_subissue_receipt"
  params := [refParam "item" "tracker_item", param "data" .text]
  bindings := [bindInput "i" "tracker_item" "item"]
  checks := [notAnActiveIssue]
  effects := [
    .create "receipt" "tracker_subissue_receipt" [("item", f "i.id"), ("data", f "input.data")]]

def trackerStartIssueTree : Command where
  name := "tracker_start_issue_tree"
  roles := ["owner"]
  params := [refParam "root" "tracker_root"]
  bindings := [bindInput "r" "tracker_root" "root"]
  effects := [
    .create "tree" "tracker_issue_tree" [("root", f "r.id"), ("tick", int 0),
      ("ready", .lit (.bool false))]]

def trackerSeedRootIssueNode : Command where
  name := "tracker_seed_root_issue_node"
  roles := ["owner"]
  params := [refParam "item" "tracker_item", refParam "tree" "tracker_issue_tree",
    param "revision" .int]
  bindings := [bindInput "i" "tracker_item" "item", bindInput "g" "tracker_issue_tree" "tree"]
  checks := [subissueTreeMismatch, subissueTreeSealed, seedIssueKind,
    check "seed_link_revision" "Supply a valid imported link revision."
      (atLeast (f "input.revision") 0)]
  effects := [
    .create "n" "tracker_issue_node" [("item", f "i.id"), ("item_id", f "i.id"),
      ("base_revision", f "input.revision")]]

def trackerSeedChildIssueNode : Command where
  name := "tracker_seed_child_issue_node"
  roles := ["owner"]
  params := [refParam "item" "tracker_item", refParam "tree" "tracker_issue_tree",
    refParam "parent" "tracker_issue_node", param "revision" .int]
  bindings := [bindInput "i" "tracker_item" "item", bindInput "g" "tracker_issue_tree" "tree",
    bindInput "p" "tracker_issue_node" "parent", bindField "pi" "tracker_item" "p" "item"]
  checks := [subissueTreeMismatch, subissueTreeSealed, seedIssueKind,
    check "seed_link_revision" "Supply a valid imported link revision."
      (atLeast (f "input.revision") 1),
    check "seed_parent_kind" "The imported parent must be an issue." (fieldIs "pi.kind" "issue"),
    subissueTrackerMismatch]
  effects := [
    .create "n" "tracker_issue_node" [("item", f "i.id"), ("item_id", f "i.id"),
      ("base_revision", f "input.revision"), ("parent", f "p.id")]]

def trackerSealIssueTree : Command where
  name := "tracker_seal_issue_tree"
  roles := ["owner"]
  params := [refParam "tree" "tracker_issue_tree"]
  bindings := [bindInput "g" "tracker_issue_tree" "tree"]
  effects := [.update "g" [("ready", .lit (.bool true))]]

def commands : List Command := [
  trackerCreateDueDate, trackerChangeDueDate, trackerRecordDueDateReceipt,
  trackerCreateCycleSettings, trackerEditCycleSettings, trackerCreateCycle, trackerAssignCycle,
  trackerChangeCycleAssignment, trackerRecordCycleScheduleReceipt, trackerSyncDueDay,
  trackerRegisterIssueNode, trackerAttachNewIssueNode, trackerReparentIssueNode,
  trackerDetachIssueNode, trackerRecordSubissueReceipt, trackerStartIssueTree,
  trackerSeedRootIssueNode, trackerSeedChildIssueNode, trackerSealIssueTree]

/-! ## Views -/

def trackerItemDueDateView : View where
  name := "tracker_item_due_date"
  root := "tracker_item"
  member := "tracker_due_date"
  relation := "item"
  reason := str "due date"

def trackerTeamCycleSettingsView : View where
  name := "tracker_team_cycle_settings"
  root := "tracker_team"
  member := "tracker_cycle_settings"
  relation := "team"
  reason := str "schedule"

def trackerTeamCyclesView : View where
  name := "tracker_team_cycles"
  root := "tracker_team"
  member := "tracker_cycle"
  relation := "team"
  reason := str "cycle"
  sort := [{ field := "number" }]

def trackerTeamOpenCyclesView : View where
  name := "tracker_team_open_cycles"
  root := "tracker_team"
  member := "tracker_cycle"
  relation := "team"
  select := neg (isSet (f "member.completed_at"))
  reason := str "cycle"
  sort := [{ field := "number" }]

def trackerTeamCompletedCyclesView : View where
  name := "tracker_team_completed_cycles"
  root := "tracker_team"
  member := "tracker_cycle"
  relation := "team"
  select := isSet (f "member.completed_at")
  reason := str "cycle"
  sort := [{ field := "number", descending := true }]

def trackerCycleAssignmentsView : View where
  name := "tracker_cycle_assignments"
  root := "tracker_cycle"
  member := "tracker_cycle_assignment"
  relation := "cycle"
  reason := str "assignment"
  sort := [{ field := "position" }]

def trackerItemCycleAssignmentView : View where
  name := "tracker_item_cycle_assignment"
  root := "tracker_item"
  member := "tracker_cycle_assignment"
  relation := "item"
  reason := str "assignment"

def views : List View := [
  trackerItemDueDateView, trackerTeamCycleSettingsView, trackerTeamCyclesView,
  trackerTeamOpenCyclesView, trackerTeamCompletedCyclesView, trackerCycleAssignmentsView,
  trackerItemCycleAssignmentView]

/-! ## Conditions -/

def conditions : List Condition := [
  { id := "valid_due_day"
    meaning := "The due date is unset or falls in the supported calendar."
    holds := .expr validDueDay
    examples := [{ env := [], holds := true },
        { env := [("input.day", .int (-719162))], holds := true },
        { env := [("input.day", .int 2932896)], holds := true },
        { env := [("input.day", .int (-719163))], holds := false },
        { env := [("input.day", .int 2932897)], holds := false }] },
  { id := "cycle_settings_weekday_allowed"
    meaning := "The start day is a weekday in calendar order."
    holds := .expr cycleSettingsWeekdayAllowed
    examples := [{ env := [("input.start_day", .int 1)], holds := true },
        { env := [("input.start_day", .int 8)], holds := false }] },
  { id := "cycle_settings_duration_allowed"
    meaning := "The schedule runs for one through eight weeks."
    holds := .expr cycleSettingsDurationAllowed
    examples := [{ env := [("input.duration_weeks", .int 8)], holds := true },
        { env := [("input.duration_weeks", .int 9)], holds := false }] },
  { id := "cycle_settings_upcoming_allowed"
    meaning := "The schedule keeps one through six future cycles."
    holds := .expr cycleSettingsUpcomingAllowed
    examples := [{ env := [("input.upcoming", .int 6)], holds := true },
        { env := [("input.upcoming", .int 7)], holds := false }] },
  { id := "cycle_settings_anchor_allowed"
    meaning := "The first date falls in the supported calendar."
    holds := .expr cycleSettingsAnchorAllowed
    examples := [{ env := [("input.anchor_on", .int 0)], holds := true },
        { env := [("input.anchor_on", .int (-719163))], holds := false }] },
  { id := "cycle_anchor_matches_weekday"
    meaning := "The first date falls on the chosen weekday."
    holds := .expr cycleAnchorMatchesWeekday
    examples := [
        { env := [("input.start_day", .int 4), ("input.anchor_on", .int 0)], holds := true },
        { env := [("input.start_day", .int 1), ("input.anchor_on", .int 0)], holds := false }] },
  { id := "previous_supplied"
    meaning := "The caller supplied a previous cycle."
    holds := .expr (isSet (f "input.previous"))
    examples := [{ env := [("input.previous", .str "Previous")], holds := true },
        { env := [], holds := false }]
    question := "Did the caller supply a previous cycle?" },
  { id := "previous_cycle_team_allowed"
    meaning := "The previous cycle is omitted or belongs to this team."
    holds := .expr previousCycleTeamAllowed
    examples := [{ env := [], holds := true },
        { env := [("input.previous", .str "P"), ("p.team", .str "A"), ("t.id", .str "B")]
          holds := false }] },
  { id := "aligned_cycle_start"
    meaning := "A new cycle starts on the schedule grid."
    holds := .expr alignedCycleStart
    examples := [
        { env := [("input.starts_on", .int 7), ("s.anchor_on", .int 0),
              ("s.duration_weeks", .int 1)]
          holds := true },
        { env := [("input.starts_on", .int 8), ("s.anchor_on", .int 0),
              ("s.duration_weeks", .int 1)]
          holds := false }] },
  { id := "cycle_end_day_allowed"
    meaning := "The cycle ends in the supported calendar."
    holds := .expr cycleEndDayAllowed
    examples := [
        { env := [("input.starts_on", .int 0), ("s.duration_weeks", .int 1)], holds := true },
        { env := [("input.starts_on", .int 2932896), ("s.duration_weeks", .int 1)], holds := false }] },
  { id := "cycle_target_team_allowed"
    meaning := "A selected cycle belongs to the issue's team."
    holds := .expr cycleTargetTeamAllowed
    examples := [{ env := [], holds := true },
        { env := [("input.cycle", .str "C"), ("c.team", .str "A"), ("i.team", .str "B")]
          holds := false }] },
  { id := "cycle_target_has_room"
    meaning := "The selected cycle can accept another issue."
    holds := .expr cycleTargetHasRoom
    examples := [{ env := [("input.cycle", .str "C"), ("c.scope", .int 999)], holds := true },
        { env := [("input.cycle", .str "C"), ("c.scope", .int 1000)], holds := false }] },
  { id := "cycle_change_has_target"
    meaning := "There is a destination cycle or an existing membership to clear."
    holds := .expr cycleChangeHasTarget
    examples := [{ env := [("a.cycle", .str "C")], holds := true }, { env := [], holds := false }] },
  { id := "active_subissue_parent"
    meaning := "The parent record is an active issue."
    holds := .expr activeSubissueParent
    examples := [{ env := [("pi.kind", .str "issue"), ("pi.deleted", .bool false)], holds := true },
        { env := [("pi.kind", .str "project"), ("pi.deleted", .bool false)], holds := false }] }]

/-! ## Decisions -/

def decisions : List AppDecision := [
  { id := "tracker_create_cycle_number"
    question := "Which number should the new cycle use?"
    purpose := "Use the number after the supplied previous cycle or start at one when it is omitted."
    command := "tracker_create_cycle"
    decides := .value "c" "number"
    outcomes := [
        { name := "Increment the previous cycle number"
          when := .cond "previous_supplied"
          value := some (plus "p.number" (int 1)) }]
    otherwise := { name := "Start at the first cycle number", value := some (int 1) } }]

/-! ## Labels and purposes -/

def notes : List Note := [
  label (.field "tracker_cycle_settings" "enabled") "Cycles enabled",
  label (.field "tracker_cycle_settings" "start_day") "Weekday to start" "weekdays",
  label (.field "tracker_cycle_settings" "duration_weeks") "Cycle duration" "weeks",
  label (.field "tracker_cycle_settings" "timezone") "Schedule time zone",
  label (.field "tracker_cycle_settings" "upcoming") "Upcoming cycles" "cycles",
  label (.field "tracker_cycle_settings" "anchor_on") "First calendar day" "days",
  label (.field "tracker_due_date" "item") "Issue with the due date",
  label (.field "tracker_due_date" "item_id") "Issue identifier",
  label (.field "tracker_due_date" "day") "Due day" "days",
  label (.field "tracker_due_date_receipt" "item") "Issue with the due date",
  label (.field "tracker_due_date_receipt" "data") "Receipt snapshot",
  label (.field "tracker_cycle_settings" "team") "Team scheduling cycles",
  label (.field "tracker_cycle_settings" "team_id") "Team identifier",
  label (.field "tracker_cycle_settings" "created_at") "Created at" "microseconds",
  label (.field "tracker_cycle_settings" "updated_at") "Updated at" "microseconds",
  label (.field "tracker_cycle" "team") "Team running the cycle",
  label (.field "tracker_cycle" "team_id") "Team identifier",
  label (.field "tracker_cycle" "number") "Cycle number" "cycles",
  label (.field "tracker_cycle" "name") "Cycle name",
  label (.field "tracker_cycle" "description") "Cycle description",
  label (.field "tracker_cycle" "starts_on") "First calendar day" "days",
  label (.field "tracker_cycle" "ends_on") "Exclusive end day" "days",
  label (.field "tracker_cycle" "timezone") "Cycle time zone",
  label (.field "tracker_cycle" "starts_at") "Start time" "microseconds",
  label (.field "tracker_cycle" "ends_at") "End time" "microseconds",
  label (.field "tracker_cycle" "completed_at") "Completed at" "microseconds",
  label (.field "tracker_cycle" "scope") "Assigned issues" "issues",
  label (.field "tracker_cycle" "created_at") "Created at" "microseconds",
  label (.field "tracker_cycle" "updated_at") "Updated at" "microseconds",
  label (.field "tracker_cycle_assignment" "item") "Issue assigned to a cycle",
  label (.field "tracker_cycle_assignment" "item_id") "Issue identifier",
  label (.field "tracker_cycle_assignment" "team") "Issue's team",
  label (.field "tracker_cycle_assignment" "cycle") "Assigned cycle",
  label (.field "tracker_cycle_assignment" "cycle_id") "Cycle identifier",
  label (.field "tracker_cycle_assignment" "position") "Issue position" "positions",
  label (.field "tracker_cycle_assignment" "updated_at") "Updated at" "microseconds",
  label (.field "tracker_cycle_schedule_receipt" "team") "Team scheduling cycles",
  label (.field "tracker_cycle_schedule_receipt" "data") "Receipt snapshot",
  label (.input "tracker_create_cycle_settings" "enabled") "Cycles enabled",
  label (.input "tracker_create_cycle_settings" "start_day") "Weekday to start" "weekdays",
  label (.input "tracker_create_cycle_settings" "duration_weeks") "Cycle duration" "weeks",
  label (.input "tracker_create_cycle_settings" "timezone") "Schedule time zone",
  label (.input "tracker_create_cycle_settings" "upcoming") "Upcoming cycles" "cycles",
  label (.input "tracker_create_cycle_settings" "anchor_on") "First calendar day" "days",
  label (.input "tracker_edit_cycle_settings" "enabled") "Cycles enabled",
  label (.input "tracker_edit_cycle_settings" "start_day") "Weekday to start" "weekdays",
  label (.input "tracker_edit_cycle_settings" "duration_weeks") "Cycle duration" "weeks",
  label (.input "tracker_edit_cycle_settings" "timezone") "Schedule time zone",
  label (.input "tracker_edit_cycle_settings" "upcoming") "Upcoming cycles" "cycles",
  label (.input "tracker_edit_cycle_settings" "anchor_on") "First calendar day" "days",
  label (.input "tracker_create_due_date" "item") "Issue with the due date",
  label (.input "tracker_create_due_date" "day") "Due day" "days",
  label (.input "tracker_change_due_date" "date") "Current due date record",
  label (.input "tracker_change_due_date" "day") "New due day" "days",
  label (.input "tracker_record_due_date_receipt" "item") "Issue with the due date",
  label (.input "tracker_record_due_date_receipt" "data") "Receipt snapshot",
  label (.input "tracker_create_cycle_settings" "team") "Team scheduling cycles",
  label (.input "tracker_edit_cycle_settings" "settings") "Team's schedule",
  label (.input "tracker_create_cycle" "settings") "Team's schedule",
  label (.input "tracker_create_cycle" "previous") "Previous cycle",
  label (.input "tracker_create_cycle" "starts_on") "First calendar day" "days",
  label (.input "tracker_create_cycle" "starts_at") "Start time" "microseconds",
  label (.input "tracker_create_cycle" "ends_at") "End time" "microseconds",
  label (.input "tracker_assign_cycle" "item") "Issue to assign",
  label (.input "tracker_assign_cycle" "cycle") "Destination cycle",
  label (.input "tracker_change_cycle_assignment" "assignment") "Current cycle assignment",
  label (.input "tracker_change_cycle_assignment" "cycle") "Destination cycle",
  label (.input "tracker_record_cycle_schedule_receipt" "team") "Team scheduling cycles",
  label (.input "tracker_record_cycle_schedule_receipt" "data") "Receipt snapshot",
  purpose (.command "tracker_create_due_date") "Set the issue's first due date.",
  { subject := .command "tracker_change_due_date"
    purpose := "Change or clear the issue's due date without losing its revision." },
  { subject := .command "tracker_record_due_date_receipt"
    purpose := "Keep the due date change available for exact retries." },
  purpose (.command "tracker_create_cycle_settings") "Establish a team's cycle schedule.",
  purpose (.command "tracker_edit_cycle_settings") "Update the schedule for future team cycles.",
  purpose (.command "tracker_create_cycle") "Create the next numbered cycle on the team's schedule.",
  purpose (.command "tracker_assign_cycle") "Assign an issue to an available cycle from its team.",
  { subject := .command "tracker_change_cycle_assignment"
    purpose := "Move the issue to another cycle or clear its assignment." },
  { subject := .command "tracker_record_cycle_schedule_receipt"
    purpose := "Keep schedule changes and generated cycles available for exact retries." },
  purpose (.total "tracker_cycle" "scope") "Count current issue assignments in the cycle.",
  { subject := .view "tracker_item_due_date"
    purpose := "Read the issue's due date and retain its revision after clearing it." },
  purpose (.view "tracker_team_cycle_settings") "Read the team's current cycle schedule.",
  purpose (.view "tracker_team_cycles") "Read the team's numbered cycles in order.",
  purpose (.view "tracker_team_open_cycles") "Read cycles that have yet to be completed.",
  purpose (.view "tracker_team_completed_cycles") "Read completed cycles starting with the latest.",
  purpose (.view "tracker_cycle_assignments") "Read a cycle's assigned issues in tracker order.",
  { subject := .view "tracker_item_cycle_assignment"
    purpose := "Read the issue's cycle assignment and its revision." },
  label (.field "tracker_item" "due_day") "Due day" "days",
  label (.input "tracker_sync_due_day" "date") "Existing due date record",
  { subject := .command "tracker_sync_due_day"
    purpose := "Copy an existing due date to its issue for issue lists." },
  label (.field "tracker_issue_node" "item") "Issue in the hierarchy",
  label (.field "tracker_issue_node" "item_id") "Issue identifier",
  label (.field "tracker_issue_node" "parent") "Parent issue node",
  label (.field "tracker_issue_node" "base_revision") "Imported link revision" "identifier",
  label (.field "tracker_issue_tree" "root") "Workspace tracker",
  label (.field "tracker_issue_tree" "tick") "Hierarchy revision" "count",
  label (.field "tracker_issue_tree" "ready") "Existing links verified",
  label (.field "tracker_subissue_receipt" "item") "Issue changed by the command",
  label (.field "tracker_subissue_receipt" "data") "Retry snapshot",
  label (.input "tracker_register_issue_node" "item") "Issue to register",
  label (.input "tracker_attach_new_issue_node" "item") "Child issue",
  label (.input "tracker_attach_new_issue_node" "parent") "Parent issue node",
  label (.input "tracker_reparent_issue_node" "node") "Child issue node",
  label (.input "tracker_reparent_issue_node" "parent") "New parent issue node",
  label (.input "tracker_detach_issue_node" "node") "Child issue node",
  label (.input "tracker_record_subissue_receipt" "item") "Issue changed by the command",
  label (.input "tracker_record_subissue_receipt" "data") "Retry snapshot",
  purpose (.command "tracker_register_issue_node") "Register an unparented issue in the hierarchy.",
  purpose (.command "tracker_attach_new_issue_node") "Add a child issue under its parent.",
  purpose (.command "tracker_reparent_issue_node") "Move a child to a different parent issue.",
  purpose (.command "tracker_detach_issue_node") "Remove the parent of an issue.",
  { subject := .command "tracker_record_subissue_receipt"
    purpose := "Keep the original hierarchy change available for an exact retry." },
  label (.input "tracker_start_issue_tree" "root") "Tracker workspace",
  label (.input "tracker_seed_child_issue_node" "parent") "Imported parent issue node",
  purpose (.command "tracker_start_issue_tree") "Initialize the issue hierarchy for the workspace.",
  { subject := .command "tracker_seal_issue_tree"
    purpose := "Enable hierarchy changes after verifying imported links." },
  label (.input "tracker_register_issue_node" "tree") "Workspace issue hierarchy",
  label (.input "tracker_attach_new_issue_node" "tree") "Workspace issue hierarchy",
  label (.input "tracker_reparent_issue_node" "tree") "Workspace issue hierarchy",
  label (.input "tracker_detach_issue_node" "tree") "Workspace issue hierarchy",
  label (.input "tracker_seal_issue_tree" "tree") "Workspace issue hierarchy",
  label (.input "tracker_seed_root_issue_node" "item") "Issue from the snapshot",
  label (.input "tracker_seed_root_issue_node" "tree") "Workspace issue hierarchy",
  { subject := .input "tracker_seed_root_issue_node" "revision"
    label := "Link revision from the snapshot"
    unit := some "identifier" },
  { subject := .command "tracker_seed_root_issue_node"
    purpose := "Restore the issue's original place in its hierarchy." },
  label (.input "tracker_seed_child_issue_node" "item") "Issue from the snapshot",
  label (.input "tracker_seed_child_issue_node" "tree") "Workspace issue hierarchy",
  { subject := .input "tracker_seed_child_issue_node" "revision"
    label := "Link revision from the snapshot"
    unit := some "identifier" },
  { subject := .command "tracker_seed_child_issue_node"
    purpose := "Restore the issue's original place in its hierarchy." }]

/-! ## Quantities -/

def quantities : List Quantity := [
  { id := "cycle_weekday_offset"
    meaning := "The number of days since Monday for the first date."
    unit := some "days"
    value := .expr (.mod (.sub (f "input.anchor_on") (int (-719162))) (int 7))
    examples := [{ env := [("input.anchor_on", .int 0)], value := .int 3 }] },
  { id := "cycle_grid_offset"
    meaning := "The remainder after whole cycle lengths from the first date."
    unit := some "days"
    value := .expr
        (.mod (.sub (f "input.starts_on") (f "s.anchor_on")) (.mul (f "s.duration_weeks") (int 7)))
    examples := [
        { env := [("input.starts_on", .int 8), ("s.anchor_on", .int 0),
              ("s.duration_weeks", .int 1)]
          value := .int 1 }] },
  { id := "cycle_end_day"
    meaning := "The exclusive end date after adding the scheduled duration."
    unit := some "days"
    value := .expr (plus "input.starts_on" (.mul (f "s.duration_weeks") (int 7)))
    examples := [
        { env := [("input.starts_on", .int 0), ("s.duration_weeks", .int 2)], value := .int 14 }] }]

/-! ## Flows -/

def flows : List Flow := [
  { id := "set_issue_due_date"
    name := "Set an issue due date"
    sentence := "A tracker member sets the issue's due date or clears it."
    main := false
    starts := .actor "tracker_member"
    ends := [.field "tracker_due_date" "day"] },
  { id := "schedule_team_cycle"
    name := "Schedule a team cycle"
    sentence := "A tracker member establishes a schedule and the team creates cycles on it."
    main := false
    starts := .actor "tracker_member"
    ends := [.field "tracker_cycle" "number"]
    decisions := ["tracker_create_cycle_number"] },
  { id := "assign_issue_cycle"
    name := "Assign an issue to a cycle"
    sentence := "A tracker member moves the issue into or out of an open cycle."
    main := false
    starts := .actor "tracker_member"
    ends := [.field "tracker_cycle_assignment" "cycle"] }]

end Cycles

end Curvier
