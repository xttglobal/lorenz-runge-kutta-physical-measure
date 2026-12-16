/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LorenzMap.Defs
import LorenzMap.Hypotheses
import LorenzMap.Interval
import LorenzMap.OneDim
import LorenzMap.Section
import LorenzMap.Trapping
import LorenzMap.LeafSpace
import LorenzMap.Physical
import LorenzMap.Convergence
import LorenzMap.FlowApprox
import LorenzMap.Main
import LorenzMap.Chain
import LorenzMap.Statistics

/-!
# The Runge–Kutta map of the Lorenz system: Lean formalisation

The root module. It imports every module of the development; the final theorem is
`LorenzMap.theoremA_of_hypotheses` in `LorenzMap/Main.lean` (Section 3 of the paper).
`LorenzMap/ReturnMap.lean` is imported through `LorenzMap/Main.lean`.
-/
