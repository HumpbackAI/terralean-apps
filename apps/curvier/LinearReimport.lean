import LinearAgentParity

open Memex Memex.KernelApp

namespace LinearPreview

/-- The re-import app at version `n`: the active Linear program, unchanged apart
from its endpoint name and version number. -/
def reimportAt (n : Nat) : App := { devV74AgentParity with name := "linear", version := n }

def reimportV1 : App := reimportAt 1

/-- Same records and fields at every step. -/
def mReimport : Migration := {}

end LinearPreview
