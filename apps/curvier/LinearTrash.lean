import LinearFilingGrant

/-! Reversible issue and project Trash for workspace owners and admins.
A deleted project keeps its issues, milestones and links. Restoring it reopens the
same project and retains all of its history. -/

open Memex Memex.KernelApp Memex.KernelAppStd

namespace LinearPreview.Trash

open AgentParity (rootT itemT lbl why)

def archiveT := "tracker_archived_project"
def receiptT := "tracker_issue_deletion_request"
def roles := ["owner", "admin"]

/- Keep the existing issue Trash type and view readable by older shell releases. -/
def projectArchive : RecordType where
  id := archiveT
  fields := [ref "root" rootT, ref "item" itemT, fld "snapshot" .text true,
    fld "deleted" .bool true, fld "revision" .int true, fld "actor_id" .uuid true,
    fld "created_at" .timestamp true, fld "updated_at" .timestamp true]
  uniques := [["item"]]
  queryable := ["item"]

def projectTrashView : View where
  name := "tracker_archived_projects"
  root := rootT
  member := archiveT
  relation := "root"
  select := f "member.deleted"
  reason := str "project in Trash"
  sort := [{ field := "updated_at", descending := true }]

def issueCommands :=
  ["tracker_delete_issue_to_trash", "tracker_delete_restored_issue",
   "tracker_restore_after_live_deletion", "tracker_restore_archive",
   "tracker_restore_archive_with_node"]

def projectChecks : List Check :=
  [check "archive_project_kind" "Choose a project." (eq (f "i.kind") (str "project")),
   check "archive_project_workspace" "Choose a project in this workspace."
      (eq (f "i.root") (f "r.id"))]

def archiveChecks (deleted : Bool) (revision : String) : List Check :=
  [check "archive_project_entry" "Choose this project's Trash entry."
      (eq (f "d.item") (f "i.id")),
   check "archive_project_entry_workspace" "Choose a Trash entry in this workspace."
      (eq (f "d.root") (f "r.id")),
   check "archive_stale_revision" "Reload Trash and use the current entry revision."
      (eq (f "d.revision") (f revision)),
   check "archive_revision_exhausted" "This Trash entry cannot accept another revision."
      (lt (f "d.revision") (int 9223372036854775807)),
   check "archive_project_entry_state" "Reload Trash and check whether the project is deleted."
      (eq (f "d.deleted") (.lit (.bool deleted)))]

def mark (deleted : Bool) : KernelApp.Effect :=
  .update "i" [("deleted", .lit (.bool deleted))]

def archiveFields (deleted : Bool) : List (String × Expr) :=
  [("deleted", .lit (.bool deleted)), ("actor_id", f "actor"), ("updated_at", f "now")]

/-- One archive entry per project, with exact retries provided by the kernel and
the hosted adapter's retained request. -/
def deleteProject (previouslyDeleted : Bool) : Command where
  name := if previouslyDeleted then "tracker_delete_restored_project" else "tracker_delete_project_to_trash"
  roles := roles
  params := [refParam "root" rootT, refParam "item" itemT, param "snapshot" .text,
    param "request" .text] ++
    (if previouslyDeleted then [refParam "archive" archiveT, param "trash_revision" .int] else [])
  bindings := [bindInput "r" rootT "root", bindInput "i" itemT "item"] ++
    (if previouslyDeleted then [bindInput "d" archiveT "archive"] else [])
  checks := projectChecks ++
    [check "archive_project_not_active" "Choose an active project." (neg (f "i.deleted"))] ++
    (if previouslyDeleted then archiveChecks false "input.trash_revision" else [])
  effects :=
    let snapshot := [("snapshot", f "input.snapshot")]
    (if previouslyDeleted then
      [.update "d" (archiveFields true ++ snapshot ++ [("revision", plus "d.revision" (int 1))])]
     else
      [.create "d" archiveT (archiveFields true ++ snapshot ++
        [("root", f "r.id"), ("item", f "i.id"), ("revision", int 1), ("created_at", f "now")])]) ++
    [mark true, .create "receipt" receiptT [("item", f "i.id"), ("request", f "input.request")]]

/-- Restore the same project. Its child records never move through Trash with it. -/
def restoreProject : Command where
  name := "tracker_restore_project"
  roles := roles
  params := [refParam "root" rootT, refParam "archive" archiveT, param "expected_revision" .int]
  bindings := [bindInput "r" rootT "root", bindInput "d" archiveT "archive",
    bindField "i" itemT "d" "item"]
  checks := projectChecks ++ archiveChecks true "input.expected_revision" ++
    [check "archive_project_not_deleted" "Choose a project currently in Trash." (f "i.deleted")]
  effects := [mark false, .update "d" (archiveFields false ++ [("revision", plus "d.revision" (int 1))])]

def commands := [deleteProject false, deleteProject true, restoreProject]

def inputLabel : String → String
  | "root" => "Tracker workspace"
  | "item" => "Project"
  | "archive" => "Project Trash entry"
  | "snapshot" => "Project snapshot"
  | "request" => "Original deletion request"
  | _ => "Last seen Trash revision"

def notes : List Note :=
  [why (.command (deleteProject false).name) "Move a project to Trash and keep its issues, milestones and history.",
   why (.command (deleteProject true).name) "Move a previously restored project back to Trash.",
   why (.command restoreProject.name) "Restore the same project with its retained issues and milestones.",
   why (.view projectTrashView.name) "Read deleted projects in most recently changed order."] ++
  projectArchive.fields.map (fun field => lbl (.field archiveT field.id)
    (match field.id with
     | "root" => "Tracker workspace"
     | "item" => "Project"
     | "snapshot" => "Project snapshot"
     | "deleted" => "In Trash"
     | "revision" => "Trash revision"
     | "actor_id" => "Last actor"
     | "created_at" => "First deletion time"
     | _ => "Last change time")
    (if field.id == "revision" then some "revisions" else none)) ++
  commands.flatMap fun c => c.params.map fun p =>
    lbl (.input c.name p.name) (inputLabel p.name)
      (if p.name == "trash_revision" || p.name == "expected_revision" then some "revisions" else none)

def upgrade (base : App) : App :=
  { base with
    version := base.version + 1
    types := base.types ++ [projectArchive]
    views := base.views ++ [projectTrashView]
    commands := (base.commands.map fun c =>
      if issueCommands.contains c.name then { c with roles := roles } else c) ++ commands
    rationale := { base.rationale with
      notes := base.rationale.notes ++ notes
      actors := base.rationale.actors ++ [{
        id := "tracker_trash_admin"
        name := "Workspace owner or admin"
        kind := .person
        calls := issueCommands ++ commands.map (·.name)
        reads := [(itemT, "deleted"), (archiveT, "revision")]
        note := "Deletes and restores issues and projects through Trash." }] } }

end LinearPreview.Trash

namespace LinearPreview

def trashV4 : App := Trash.upgrade durableFilingGrantV3
def mTrash : Migration := {}

end LinearPreview
