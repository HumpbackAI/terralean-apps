import Tracker.DuplicateWorkflow

/-!
# Curvier's tracker

The tracker grew one feature at a time, and the modules under `Tracker/` follow that order:
each adds its record types, counts, commands, views and the reasons behind them (conditions,
decisions, labels and flows). `tracker` puts them together. The order of every list is part of
the program, so a feature's additions stay in the module that introduced them, and later
changes to an earlier command are written into that command where it is defined.
-/

open Memex Memex.KernelApp

namespace Curvier

/-- The tracker: every feature module's records, commands, views and reasons, in order.
It keeps the name and version it had before the agent upgrades; `LinearReimport` gives the
running app its own name and version. -/
def tracker : App where
  name := "linear_preview"
  version := 73
  types :=
    Board.types ++ Workspace.types ++ Labels.types ++ Reactions.types ++ Cycles.types ++
    Assignments.types ++ Filters.types ++ Templates.types ++ Administration.types ++
    Agents.types ++ History.types ++ Trash.types ++ Subscriptions.types ++ Rollover.types ++
    Conversion.types ++ Activity.types ++ Notices.types ++ Blockers.types ++ Duplicates.types ++
    DuplicateWorkflow.types
  rollups :=
    Board.rollups ++ Workspace.rollups ++ Labels.rollups ++ Cycles.rollups ++
    Assignments.rollups ++ Filters.rollups ++ Templates.rollups ++ Administration.rollups ++
    Agents.rollups ++ History.rollups ++ Subscriptions.rollups ++ Blockers.rollups ++
    DuplicateWorkflow.rollups
  followOns :=
    Cycles.followOns ++ Administration.followOns ++ History.followOns ++ Trash.followOns ++
    Subscriptions.followOns ++ Blockers.followOns
  commands :=
    Board.commands ++ Workspace.commands ++ Labels.commands ++ Reactions.commands ++
    Cycles.commands ++ Assignments.commands ++ Filters.commands ++ Planning.commands ++
    Templates.commands ++ Administration.commands ++ Agents.commands ++ History.commands ++
    Trash.commands ++ Subscriptions.commands ++ Rollover.commands ++ Conversion.commands ++
    Activity.commands ++ Notices.commands ++ Blockers.commands ++ Duplicates.commands ++
    DuplicateWorkflow.commands
  views :=
    Board.views ++ Workspace.views ++ Labels.views ++ Reactions.views ++ Cycles.views ++
    Assignments.views ++ Filters.views ++ Planning.views ++ Templates.views ++
    Administration.views ++ Agents.views ++ History.views ++ Trash.views ++ Subscriptions.views ++
    Rollover.views ++ Notices.views ++ Blockers.views ++ DuplicateWorkflow.views
  timeTriggers :=
    Agents.timeTriggers
  rationale := {
    conditions :=
      Board.conditions ++ Workspace.conditions ++ Labels.conditions ++ Reactions.conditions ++
      Cycles.conditions ++ Assignments.conditions ++ Planning.conditions ++ Templates.conditions ++
      Administration.conditions ++ Agents.conditions ++ History.conditions ++ Trash.conditions ++
      Subscriptions.conditions ++ Rollover.conditions ++ Conversion.conditions ++
      Activity.conditions ++ Notices.conditions ++ Blockers.conditions ++ Duplicates.conditions ++
      DuplicateWorkflow.conditions
    decisions :=
      Board.decisions ++ Workspace.decisions ++ Labels.decisions ++ Reactions.decisions ++
      Cycles.decisions ++ Assignments.decisions ++ Planning.decisions ++
      Administration.decisions ++ Agents.decisions ++ Trash.decisions ++ Subscriptions.decisions ++
      Rollover.decisions
    notes :=
      Board.notes ++ Workspace.notes ++ Labels.notes ++ Reactions.notes ++ Cycles.notes ++
      Assignments.notes ++ Filters.notes ++ Planning.notes ++ Templates.notes ++
      Administration.notes ++ Agents.notes ++ History.notes ++ Trash.notes ++
      Subscriptions.notes ++ Rollover.notes ++ Conversion.notes ++ Activity.notes ++
      Notices.notes ++ Blockers.notes ++ Duplicates.notes ++ DuplicateWorkflow.notes
    quantities :=
      Cycles.quantities ++ Rollover.quantities
    purpose := "Track workspace planning and issue workflows while retaining the source tracker capture."
    actors :=
      Board.actors ++ Workspace.actors ++ Agents.actors
    flows :=
      Workspace.flows ++ Labels.flows ++ Reactions.flows ++ Cycles.flows ++ Assignments.flows ++
      Planning.flows ++ Administration.flows ++ Agents.flows ++ Trash.flows ++
      Subscriptions.flows ++ Rollover.flows
    steps :=
      Board.steps }

end Curvier
