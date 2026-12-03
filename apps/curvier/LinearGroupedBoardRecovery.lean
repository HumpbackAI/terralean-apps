import LinearGroupedBoard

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
