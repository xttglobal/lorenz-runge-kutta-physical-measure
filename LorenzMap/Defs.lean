/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# The Lorenz field, the Runge–Kutta map, empirical measures, basins, physical measures

The objects of Theorem A: the Lorenz field `f` at `(σ, ρ, β) = (10, 28, 8/3)`, the classical
fourth-order Runge–Kutta map `Φ_h`, empirical measures, basins and physical measures of a map
(Section 1), time averages and basins of a flow, downward crossings of the plane
`{z = 27}` (Section 2), and the symmetry `S`. Everything here is a concrete definition;
nothing is assumed.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace LorenzMap

/-- Euclidean 3-space; coordinates `p 0 = x`, `p 1 = y`, `p 2 = z`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The Lorenz field at `(σ, ρ, β) = (10, 28, 8/3)`:
`f(x, y, z) = (σ (y - x), x (ρ - z) - y, x y - β z)`. -/
def lorenz (p : E3) : E3 :=
  !₂[10 * (p 1 - p 0), p 0 * (28 - p 2) - p 1, p 0 * p 1 - 8 / 3 * p 2]

/-- The classical fourth-order Runge–Kutta increment, `(k₁ + 2k₂ + 2k₃ + k₄)/6`. -/
def rk4Incr (h : ℝ) (x : E3) : E3 :=
  let k₁ := lorenz x
  let k₂ := lorenz (x + (h / 2) • k₁)
  let k₃ := lorenz (x + (h / 2) • k₂)
  let k₄ := lorenz (x + h • k₃)
  (1 / 6 : ℝ) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄)

/-- The classical RK4 map with step `h`:
`Φ_h x = x + (h/6)(k₁ + 2k₂ + 2k₃ + k₄)`, `k₁ = f x`, `k₂ = f (x + (h/2) k₁)`,
`k₃ = f (x + (h/2) k₂)`, `k₄ = f (x + h k₃)`. -/
def rk4 (h : ℝ) (x : E3) : E3 := x + h • rk4Incr h x

lemma rk4_eq (h : ℝ) (x : E3) :
    rk4 h x = x + (h / 6) • (lorenz x + (2 : ℝ) • lorenz (x + (h / 2) • lorenz x)
      + (2 : ℝ) • lorenz (x + (h / 2) • lorenz (x + (h / 2) • lorenz x))
      + lorenz (x + h • lorenz (x + (h / 2) • lorenz (x + (h / 2) • lorenz x)))) := by
  simp only [rk4, rk4Incr, smul_smul]
  congr 2
  ring

/-- The empirical measure `(1/(n+1)) Σ_{k ≤ n} δ_{G^k x}` of the first `n + 1` points of the orbit. -/
def empiricalMeasure (G : E3 → E3) (x : E3) (n : ℕ) : Measure E3 :=
  ((n + 1 : ℝ≥0∞)⁻¹) • ∑ k ∈ Finset.range (n + 1), Measure.dirac (G^[k] x)

instance (G : E3 → E3) (x : E3) (n : ℕ) : IsProbabilityMeasure (empiricalMeasure G x n) := by
  constructor
  simp only [empiricalMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul]
  push_cast
  rw [ENNReal.inv_mul_cancel] <;> simp

/-- The empirical measure as a probability measure. -/
def empirical (G : E3 → E3) (x : E3) (n : ℕ) : ProbabilityMeasure E3 :=
  ⟨empiricalMeasure G x n, inferInstance⟩

/-- The basin of a probability measure `ν` for a map `G`: the points whose empirical measures
converge to `ν` weak-* (the topology of `ProbabilityMeasure`, i.e. convergence of integrals of
bounded continuous functions). -/
def basin (G : E3 → E3) (ν : ProbabilityMeasure E3) : Set E3 :=
  {x | Tendsto (empirical G x) atTop (𝓝 ν)}

/-- `ν` is `G`-invariant. -/
def IsInvariant (G : E3 → E3) (ν : ProbabilityMeasure E3) : Prop :=
  Measure.map G (ν : Measure E3) = ν

/-- A physical measure of `G` (Section 1): an invariant probability measure whose basin
has positive Lebesgue measure. -/
def IsPhysical (G : E3 → E3) (ν : ProbabilityMeasure E3) : Prop :=
  IsInvariant G ν ∧ 0 < volume (basin G ν)

/-- Time average `(1/T) ∫₀ᵀ g(φ^t x) dt` along a (semi)flow `φ`. -/
def flowAvg (φ : ℝ → E3 → E3) (g : E3 → ℝ) (x : E3) (T : ℝ) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, g (φ t x)

/-- Basin of `ν` for the flow `φ`: points whose time averages of every bounded continuous
function converge to its `ν`-integral (weak-* convergence of the empirical time measures). -/
def flowBasin (φ : ℝ → E3 → E3) (ν : ProbabilityMeasure E3) : Set E3 :=
  {x | ∀ g : E3 →ᵇ ℝ, Tendsto (flowAvg φ g x) atTop (𝓝 (∫ y, g y ∂(ν : Measure E3)))}

/-- The forward orbit of `x` under `φ` crosses the plane `{z = 27}` downward and transversally at
time `s`: `z(φ^s x) = 27` and `ż < 0` there. -/
def DownCross (φ : ℝ → E3 → E3) (x : E3) (s : ℝ) : Prop :=
  (φ s x) 2 = 27 ∧ (lorenz (φ s x)) 2 < 0

/-- The symmetry `S(x, y, z) = (-x, -y, z)` of the Lorenz equations. -/
def symS (p : E3) : E3 := !₂[-p 0, -p 1, p 2]

end LorenzMap
