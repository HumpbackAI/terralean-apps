import LinearViewProjections

/-!
# Curvier

Curvier is a Linear-style issue tracker written as a TerraLean app. This file is the
entrypoint for a new install. `LinearPreview.viewProjectionsV10` is the program we
run today, which reached version 10 through nine upgrades. A new install starts its own
version line at 1, so `app` is that same program numbered as a first version.

We run it under the name `linear`. A new install is named `curvier`, so its endpoint is
`/w/<workspace>/mcp/curvier`. Nothing else differs from the program we run.
-/

open Memex.KernelApp

namespace Curvier

/-- Curvier as a first install: the program we run, named `curvier` and numbered as
version 1. -/
def app : App := { LinearPreview.viewProjectionsV10 with name := "curvier", version := 1 }

end Curvier
