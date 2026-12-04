import LinearTrash

/-! Three upgrades that add the workspace board views grouped by workflow state:
version 5 adds them, version 6 withdraws them until their indexes exist, and
version 7 serves them again. -/

section

/-! The workspace board's two orderings share a stored grouping field. The
kernel maintains it whenever an issue changes status, including on import. -/

open Memex Memex.KernelApp Memex.KernelAppStd

namespace LinearPreview.GroupedBoard

def statuses := [("backlog", "todo"), ("in_progress", "in_review"), ("done", "canceled")]

def canonical := statuses.flatMap fun (a, b) => [a, b]

def inPair (a b : String) : Expr := either (eq (f "status") (str a)) (eq (f "status") (str b))

def pairId (a : String) := "board_status_" ++ a

def canonicalStatus : Expr :=
  either (inPair "backlog" "todo") (either (inPair "in_progress" "in_review")
    (inPair "done" "canceled"))

def bucket : Expr :=
  .ite canonicalStatus (f "status") (str "other")

def conditions : List Condition :=
  (statuses.map fun (a, b) => {
    id := pairId a
    meaning := "The issue has status " ++ a ++ " or " ++ b ++ "."
    holds := .expr (inPair a b)
    examples := [⟨[("status", .str a)], true⟩, ⟨[("status", .str "custom")], false⟩]
  }) ++ [{
    id := "board_status_canonical"
    meaning := "The issue uses one of the workspace board's standard statuses."
    holds := .any (.cond (pairId "backlog"))
      (.any (.cond (pairId "in_progress")) (.cond (pairId "done")))
    examples := [⟨[("status", .str "todo")], true⟩, ⟨[("status", .str "custom")], false⟩]
  }]

def board (updated : Bool) : View where
  name := if updated then "tracker_board_grouped_updated" else "tracker_board_grouped_created"
  root := "tracker_root"
  member := "tracker_item"
  relation := "root"
  select := both (neg (f "member.deleted")) (eq (f "member.kind") (str "issue"))
  reason := f "member.board_bucket"
  sort := [{ field := "board_bucket" },
    { field := if updated then "updated_at" else "position", descending := updated }]

def upgrade (base : App) : App :=
  { base with
    version := base.version + 1
    types := base.types.map fun t => if t.id == "tracker_item" then
      { t with fields := t.fields ++ [choice "board_bucket" (canonical ++ ["other"])] }
      else t
    computed := base.computed ++ [⟨"tracker_item", 1, [⟨"board_bucket", bucket, .stored⟩]⟩]
    views := base.views ++ [board false, board true]
    rationale := { base.rationale with
      conditions := base.rationale.conditions ++ conditions
      notes := base.rationale.notes ++
      [⟨.field "tracker_item" "board_bucket", "Workspace board column", none,
        "Group active issues by status and put every other status in Other."⟩,
       ⟨.computed "tracker_item" "board_bucket", "", none,
        "Keep each standard status in its own column and group all other statuses together."⟩,
       ⟨.view (board false).name, "Workspace board by creation", none,
        "Read one page per requested status bucket in creation order."⟩,
       ⟨.view (board true).name, "Workspace board by update", none,
        "Read one page per requested status bucket in most recently updated order."⟩] } }

end LinearPreview.GroupedBoard

namespace LinearPreview

def groupedBoardV5 : App := GroupedBoard.upgrade trashV4
def mGroupedBoard : Migration := {}

end LinearPreview

end

section

/-! Restore the previously served board contract while retaining the stored
grouping field. The two v5 views need readable indexes before they can serve. -/

open Memex.KernelApp

namespace LinearPreview

def groupedBoardRecoveryV6 : App :=
  { groupedBoardV5 with
    version := groupedBoardV5.version + 1
    views := groupedBoardV5.views.filter fun view =>
      view.name != (GroupedBoard.board false).name &&
      view.name != (GroupedBoard.board true).name
    rationale := { groupedBoardV5.rationale with
      notes := groupedBoardV5.rationale.notes.filter fun note =>
        note.subject != .view (GroupedBoard.board false).name &&
        note.subject != .view (GroupedBoard.board true).name } }

def mGroupedBoardRecovery : Migration := {}

end LinearPreview

end

section

/-! Restore the grouped views on a platform that admits both order indexes.
The recovery version already stores and maintains the board bucket. -/

open Memex.KernelApp

namespace LinearPreview

def groupedBoardIndexedV7 : App :=
  { groupedBoardV5 with version := groupedBoardRecoveryV6.version + 1 }

def mGroupedBoardIndexed : Migration := {}

end LinearPreview

end
