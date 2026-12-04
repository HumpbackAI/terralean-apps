import LinearCommentMentions

/-! The two workspace board views include the stored fields needed to display
an issue's state. A label view traverses the same checked label links as v9, in
issue order. The upgrade leaves catalog declarations, commands and data alone. -/

open Memex Memex.KernelApp Memex.KernelAppStd

namespace LinearPreview

def stateDisplay : ViewInclude where
  through := ["state"]
  fields := ["key", "name", "category", "position", "active", "system", "color"]

def issuesWithLabel : View where
  name := "tracker_issues_with_label"
  root := "tracker_label"
  member := "tracker_item"
  viaLink := some { type := "tracker_item:labels", rootField := "target", memberField := "source" }
  select := both (neg (f "member.deleted")) (eq (f "member.kind") (str "issue"))
  reason := str "issue"
  sort := [{ field := "position" }]
  includes := [stateDisplay]

def includeStateDisplay (view : View) : View :=
  if view.name == "tracker_board_grouped_created" || view.name == "tracker_board_grouped_updated"
  then { view with includes := [stateDisplay] }
  else view

def v10SealPromise : Promise :=
  { CommentMentions.sealPromise with backing := .preserved "LinearPreview.viewProjectionSeal" }

def viewProjectionsV10 : App :=
  { commentMentionsV9 with
    version := commentMentionsV9.version + 1
    views := commentMentionsV9.views.map includeStateDisplay ++ [issuesWithLabel]
    rationale := { commentMentionsV9.rationale with
      promises := commentMentionsV9.rationale.promises.map fun p =>
        if p.id == v10SealPromise.id then v10SealPromise else p
      notes := commentMentionsV9.rationale.notes ++
        [⟨.view issuesWithLabel.name, "Issues with a label", none,
          "List active issues with this label in issue order, including their display state."⟩] } }

def mViewProjections : Migration := {}

/-- This version changes only views. The retained comment archive guard still holds
for every caller of the same commands. -/
theorem viewProjectionSeal : v10SealPromise.PreservedForEveryCaller viewProjectionsV10 :=
  CommentMentions.archive_explicitly_sealed

end LinearPreview
