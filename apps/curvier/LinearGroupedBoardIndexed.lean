import LinearGroupedBoardRecovery

/-! Restore the grouped views on a platform that admits both order indexes.
The recovery version already stores and maintains the board bucket. -/

open Memex.KernelApp

namespace LinearPreview

def groupedBoardIndexedV7 : App :=
  { groupedBoardV5 with version := groupedBoardRecoveryV6.version + 1 }

def mGroupedBoardIndexed : Migration := {}

end LinearPreview
