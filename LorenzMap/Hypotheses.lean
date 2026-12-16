/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LorenzMap.Defs
import LorenzMap.OneDim
import LorenzMap.Section

/-!
# The hypotheses of the final theorem

Every structure and proposition of this file named in a docstring as a hypothesis is a hypothesis
of the final theorem `LorenzMap.theoremA_of_hypotheses`. None is proved in this development. Each
docstring says which statement of the paper it stands for and, for the steps of the proof, why it
is not formalised. There are three groups:
* published theorems and standard results (Section 2): `SingularHyperbolic`,
  `PhysicalMeasure`, `SRBUniqueness`, `FlowAndLyapunov`, `TuckerSection` (this file) and
  `BirkhoffPointwise` (`LorenzMap/Chain.lean`);
* the certified computations of Section 2.3: `Itinerary`, `StatementD`, `A1`,
  `A2`, `A3`, `A4`, with the centre curve `SecData.Y`;
* steps of the proof that are not formalised: `StepLeafSpace`, `StepPointForm`, `StepExpansion`,
  `StepTransversality`, `StepConvergence` (this file) and `StepChain`, `StepSaturatedNull`,
  `StepCesaro`, `StepZeroOne` (`LorenzMap/Chain.lean`). Each step is an implication whose
  premises include the conjunction `Inputs` of the first two groups without `BirkhoffPointwise`.
Continuity of the return map on `N ∖ Γ` (Lemma 12.1(c)) is not a hypothesis: it is proved
in `LorenzMap/ReturnMap.lean`.

The data (Tucker's section, the leaf relation and the leaf coordinate, the transversality
constants, the chain on discs) are parameters of the final theorem; the hypotheses are statements
about those parameters. The final theorem holds for every choice of parameters that satisfies all
hypotheses.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction InnerProductSpace

noncomputable section

namespace LorenzMap

/-! ## Auxiliary definitions used in the statements of the hypotheses -/

/-- Squared area of the parallelogram spanned by `u, v` (Gram determinant). -/
def area2 (u v : E3) : ℝ := ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2

/-- Norm of the second exterior power of a linear map of `E3`: the largest area of the image of
an orthonormal pair. -/
def ext2Norm (A : E3 →L[ℝ] E3) : ℝ :=
  ⨆ (u : E3) (v : E3) (_ : ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0), Real.sqrt (area2 (A u) (A v))

/-- `log` of the largest norm of an exterior power of `A` (degrees 0 to 3); its growth rate
along an orbit is the sum of the positive Lyapunov exponents. -/
def logExtGrowth (A : E3 →L[ℝ] E3) : ℝ :=
  Real.log (max 1 (max ‖A‖ (max (ext2Norm A) |LinearMap.det (A : E3 →ₗ[ℝ] E3)|)))

/-- The integral of the sum of the positive Lyapunov exponents of the differentiable map `G`
with respect to `ν`: `limsup_n (1/n) ∫ log max_k ‖Λ^k DGⁿ‖ dν` (by Oseledets and the
subadditive ergodic theorem this is `∫ Σ λᵢ⁺ dν` for invariant `ν`). -/
def posExpSum (G : E3 → E3) (ν : Measure E3) : ℝ :=
  limsup (fun n : ℕ => (n : ℝ)⁻¹ * ∫ x, logExtGrowth (fderiv ℝ (G^[n]) x) ∂ν) atTop

/-- `ν`-almost every point has a positive Lyapunov exponent for `G`: the largest exponent
`limsup_n (1/n) log ‖DGⁿ(x)‖` is positive. -/
def PosExponentAE (G : E3 → E3) (ν : Measure E3) : Prop :=
  ∀ᵐ x ∂ν, 0 < limsup (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖fderiv ℝ (G^[n]) x‖) atTop

/-- A finite measurable partition of `E3`, indexed by `Fin k`. -/
def IsMeasPartition {k : ℕ} (P : Fin k → Set E3) : Prop :=
  (∀ i, MeasurableSet (P i)) ∧ (⋃ i, P i) = univ ∧ Pairwise fun i j => Disjoint (P i) (P j)

/-- Entropy of the join `P ∨ G⁻¹P ∨ … ∨ G^{-(n-1)}P`. -/
def joinEntropy (G : E3 → E3) (ν : Measure E3) {k : ℕ} (P : Fin k → Set E3) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Fin k, Real.negMulLog (ν (⋂ i : Fin n, G^[i] ⁻¹' P (w i))).toReal

/-- Kolmogorov–Sinai entropy of `G` with respect to `ν`, as an extended real:
`sup_P limsup_n (1/n) H_ν(P ∨ … ∨ G^{-(n-1)}P)` over finite measurable partitions. -/
def ksEntropy (G : E3 → E3) (ν : Measure E3) : EReal :=
  ⨆ (k : ℕ) (P : Fin k → Set E3) (_ : IsMeasPartition P),
    ((limsup (fun n : ℕ => (n : ℝ)⁻¹ * joinEntropy G ν P n) atTop : ℝ) : EReal)

/-- The strong stable set of `x` for the semiflow `φ` at rate `lam`. -/
def strongStable (φ : ℝ → E3 → E3) (lam : ℝ) (x : E3) : Set E3 :=
  {z | ∃ C : ℝ, ∀ t ≥ 0, dist (φ t z) (φ t x) ≤ C * Real.exp (-lam * t)}

/-- The topological basin of `Λ`: points whose forward orbit tends to `Λ`. -/
def topBasin (φ : ℝ → E3 → E3) (Λ : Set E3) : Set E3 :=
  {x | Tendsto (fun t => infDist (φ t x) Λ) atTop (𝓝 0)}

/-! ## The flow and a Lyapunov function -/

/-- **Hypothesis: the Lorenz semiflow and Wilson's Lyapunov function** (standard results,
Section 2.2; Proposition 4.2(a)). The standard results that the formalised part
of the proof uses: `φ` is a semiflow of the Lorenz field (`φ⁰ = id`, `t ↦ φ^t x` solves
`ẋ = f(x)` for `t ≥ 0`, the semigroup law, joint continuity, each `φ^t` is `C¹`); and `V` is a
Lyapunov function of `Λ` in the sense of Wilson's theorem (F. W. Wilson, Trans. AMS 139 (1969)):
`V` is `C¹` and `≥ 0`, `V⁻¹(0) = Λ`, the sublevel set `{V ≤ c₀}` (`c₀ > 0`) is compact and lies in
the topological basin of `Λ`, and `V` decreases strictly along `f` on `{V ≤ c₀} ∖ Λ`.

The other standard results of Section 2.2 (Ruelle's inequality, Oseledets, Pesin
unstable manifolds, Abramov–Rokhlin, the uniform bound for subadditive cocycles, …) are used only
inside the steps that are not formalised, and enter through those hypotheses.

Not formalised: global existence for the Lorenz equations and Wilson's converse Lyapunov theorem
are not in Mathlib. -/
structure FlowAndLyapunov (φ : ℝ → E3 → E3) (Λ : Set E3) (V : E3 → ℝ) (c₀ : ℝ) : Prop where
  flow_zero : ∀ x, φ 0 x = x
  flow_ode : ∀ x, ∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun s => φ s x) (lorenz (φ t x)) (Ici 0) t
  flow_add : ∀ x, ∀ s ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), φ (s + t) x = φ t (φ s x)
  flow_cont : ContinuousOn (fun q : ℝ × E3 => φ q.1 q.2) (Ici 0 ×ˢ univ)
  flow_diff : ∀ t ≥ (0 : ℝ), ContDiff ℝ 1 (φ t)
  V_smooth : ContDiff ℝ 1 V
  c₀_pos : 0 < c₀
  V_nonneg : ∀ x, 0 ≤ V x
  V_zero : ∀ x, V x = 0 ↔ x ∈ Λ
  V_compact : IsCompact {x | V x ≤ c₀}
  V_decrease : ∀ x, V x ≤ c₀ → x ∉ Λ → fderiv ℝ V x (lorenz x) < 0
  V_basin : {x | V x ≤ c₀} ⊆ topBasin φ Λ

/-! ## Singular hyperbolicity of the attractor -/

/-- **Hypothesis: Theorem 2.1 and Theorem 2.3** (Tucker; Morales–Pacifico–Pujals;
Araújo–Melbourne). Singular hyperbolicity of the Lorenz attractor `Λ` at `(10, 28, 8/3)`, the
strong stable bundle `E^s` on a forward invariant neighbourhood `U₀`, and the `C^{1+α}` strong
stable foliation.

Encoded: `Λ ∋ 0` is compact, invariant (`φ^t(Λ) = Λ`), attracting (`Λ = ⋂_{t ≥ 0} φ^t(U′)` for an
open forward invariant `U′ ⊃ Λ`) and transitive (a point of `Λ` has a dense forward orbit); there
are an open forward invariant `U₀ ⊃ Λ`, a line field `E^s` on `U₀`, invariant, continuous and
uniformly contracted (`‖Dφ^t v‖ ≤ C e^{−λt} ‖v‖`), and a plane field `E^{cu}` on `Λ`, invariant
and complementary to `E^s`, with domination and uniform expansion of area in `E^{cu}`; and around
every point of `U₀` a `C^{1+α}` chart whose plaques (the lines parallel to the first coordinate
axis) lie in strong stable sets at rate `λ` and are tangent to `E^s`.

Not formalised: these are published theorems; Tucker's part is computer-assisted. -/
structure SingularHyperbolic (φ : ℝ → E3 → E3) (Λ : Set E3) : Prop where
  zero_mem : (0 : E3) ∈ Λ
  compact : IsCompact Λ
  invariant : ∀ t ≥ (0 : ℝ), φ t '' Λ = Λ
  attracting : ∃ U' : Set E3, IsOpen U' ∧ Λ ⊆ U' ∧ (∀ t ≥ (0 : ℝ), φ t '' U' ⊆ U') ∧
    Λ = ⋂ t ∈ Ici (0 : ℝ), φ t '' U'
  transitive : ∃ x ∈ Λ, Λ ⊆ closure ((fun t => φ t x) '' Ici 0)
  singHyp : ∃ (U₀ : Set E3) (Es Ecu : E3 → Submodule ℝ E3) (C lam α : ℝ),
    IsOpen U₀ ∧ Λ ⊆ U₀ ∧ (∀ t ≥ (0 : ℝ), φ t '' U₀ ⊆ U₀) ∧ 0 < C ∧ 0 < lam ∧ 0 < α ∧ α < 1 ∧
    (∀ x ∈ U₀, Module.finrank ℝ (Es x) = 1) ∧
    (∀ x ∈ Λ, Module.finrank ℝ (Ecu x) = 2 ∧ IsCompl (Es x) (Ecu x)) ∧
    (∀ t ≥ (0 : ℝ), ∀ x ∈ U₀, (Es x).map (fderiv ℝ (φ t) x : E3 →ₗ[ℝ] E3) = Es (φ t x)) ∧
    (∀ t ≥ (0 : ℝ), ∀ x ∈ Λ, (Ecu x).map (fderiv ℝ (φ t) x : E3 →ₗ[ℝ] E3) = Ecu (φ t x)) ∧
    (∀ t ≥ (0 : ℝ), ∀ x ∈ U₀, ∀ v ∈ Es x,
      ‖fderiv ℝ (φ t) x v‖ ≤ C * Real.exp (-lam * t) * ‖v‖) ∧
    (∀ t ≥ (0 : ℝ), ∀ x ∈ Λ, ∀ v ∈ Es x, ∀ w ∈ Ecu x,
      ‖fderiv ℝ (φ t) x v‖ * ‖w‖ ≤ C * Real.exp (-lam * t) * ‖v‖ * ‖fderiv ℝ (φ t) x w‖) ∧
    (∀ t ≥ (0 : ℝ), ∀ x ∈ Λ, ∀ w₁ ∈ Ecu x, ∀ w₂ ∈ Ecu x,
      C⁻¹ * Real.exp (lam * t) * Real.sqrt (area2 w₁ w₂) ≤
        Real.sqrt (area2 (fderiv ℝ (φ t) x w₁) (fderiv ℝ (φ t) x w₂))) ∧
    (∀ x ∈ U₀, ∃ O ∈ 𝓝 x, ∃ e : E3 → E3, ContinuousOn e O ∧
      ∀ y ∈ O ∩ U₀, e y ≠ 0 ∧ Es y = Submodule.span ℝ {e y}) ∧
    (∀ x ∈ U₀, ∃ (ch : OpenPartialHomeomorph E3 E3) (K : ℝ), x ∈ ch.source ∧
      ContDiffOn ℝ 1 ch ch.source ∧ ContDiffOn ℝ 1 ch.symm ch.target ∧
      (∀ y ∈ ch.source, ∀ z ∈ ch.source,
        ‖fderiv ℝ ch y - fderiv ℝ ch z‖ ≤ K * dist y z ^ α) ∧
      (∀ y ∈ ch.target, ∀ z ∈ ch.target,
        ‖fderiv ℝ ch.symm y - fderiv ℝ ch.symm z‖ ≤ K * dist y z ^ α) ∧
      (∀ y ∈ ch.source, ∀ z ∈ ch.source, (∀ i : Fin 3, i ≠ 0 → ch z i = ch y i) →
        z ∈ strongStable φ lam y) ∧
      (∀ y ∈ ch.source, fderiv ℝ ch.symm (ch y) (EuclideanSpace.single 0 1) ∈ Es y))

/-! ## The physical measure of the flow -/

/-- **Hypothesis: Theorem 2.4, first two sentences** (Araújo–Pacifico–Pujals–
Viana, Theorem B and Corollary 4). `μ` is a probability measure on `Λ`, invariant and ergodic for
the flow; Lebesgue-a.e. point of the topological basin of `Λ` lies in the basin of `μ` for the
flow; and `μ` is the only flow-invariant probability measure on `Λ` whose basin for the flow has
positive Lebesgue measure.

Not formalised: a published theorem. -/
structure PhysicalMeasure (φ : ℝ → E3 → E3) (Λ : Set E3) (μ : ProbabilityMeasure E3) : Prop where
  carried : (μ : Measure E3) Λ = 1
  invariant : ∀ t ≥ (0 : ℝ), IsInvariant (φ t) μ
  ergodic : ∀ A : Set E3, MeasurableSet A → (∀ t ≥ (0 : ℝ), φ t ⁻¹' A = A) →
    (μ : Measure E3) A = 0 ∨ (μ : Measure E3) A = 1
  basin_ae : ∀ᵐ x ∂(volume : Measure E3), x ∈ topBasin φ Λ → x ∈ flowBasin φ μ
  unique : ∀ ν : ProbabilityMeasure E3, (ν : Measure E3) Λ = 1 →
    (∀ t ≥ (0 : ℝ), IsInvariant (φ t) ν) → 0 < volume (flowBasin φ ν) → ν = μ

/-! ## Uniqueness of SRB measures; absolutely continuous unstable conditionals -/

/-- **Hypothesis: Theorem 2.5** (Leplaideur–Yang, with Ledrappier–Young).
(i) A flow-invariant probability measure on `Λ` that has a positive Lyapunov exponent for `φ¹`
almost everywhere and whose entropy for `φ¹` equals the integral of the sum of its positive
Lyapunov exponents for `φ¹` is `μ` (exponents and entropy as defined in this file). (ii) The conditional measures of `μ` on unstable manifolds are equivalent
to Lebesgue measure, in the form used in Lemma 16.7: for `μ`-a.e. `x` there is a `C¹` arc
`γ x` on `(−1, 1)` with `γ x 0 = x` and non-vanishing derivative, whose points are backward
asymptotic to the orbit of `x` at an exponential rate, and every `μ`-null set meets `μ`-a.e. arc
`γ x` in a Lebesgue-null set of parameters. No measurability of `x ↦ γ x` is required.

Not formalised: published theorems; Kolmogorov–Sinai entropy, Lyapunov exponents and Pesin theory
are not in Mathlib. -/
structure SRBUniqueness (φ : ℝ → E3 → E3) (Λ : Set E3) (μ : ProbabilityMeasure E3) : Prop where
  srb_unique : ∀ ν : ProbabilityMeasure E3, (ν : Measure E3) Λ = 1 →
    (∀ t ≥ (0 : ℝ), IsInvariant (φ t) ν) → PosExponentAE (φ 1) ν →
    ksEntropy (φ 1) ν = ((posExpSum (φ 1) ν : ℝ) : EReal) → ν = μ
  unstable_ac : ∃ (γ : E3 → ℝ → E3) (lam : ℝ), 0 < lam ∧
    (∀ᵐ x ∂(μ : Measure E3), γ x 0 = x ∧ ContDiff ℝ 1 (γ x) ∧ (∀ s, deriv (γ x) s ≠ 0) ∧
      ∃ C : ℝ, ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ t ≥ (0 : ℝ), ∃ a b : E3,
        φ t a = γ x s ∧ φ t b = x ∧ dist a b ≤ C * Real.exp (-lam * t)) ∧
    ∀ Z : Set E3, (μ : Measure E3) Z = 0 →
      ∀ᵐ x ∂(μ : Measure E3), volume {s ∈ Ioo (-1 : ℝ) 1 | γ x s ∈ Z} = 0

/-! ## The section data

Tucker's section, the return map, the centre curve, the leaves of the trace foliation and the
unstable branch are data of the final theorem, bundled in `SecData`. The hypotheses below are
statements about them. -/

/-- Tucker's coordinates on `{z = 27}` (Theorem 2.6): `K₂,₃ = (9 ± √1201)/20`. -/
def K2 : ℝ := (9 + Real.sqrt 1201) / 20

/-- `K₃ = (9 − √1201)/20`. -/
def K3 : ℝ := (9 - Real.sqrt 1201) / 20

/-- Tucker's coordinate `x₁` of a point (or tangent vector) of the plane `{z = 27}`, from
`x = x₁ + x₂`, `y = K₂x₁ + K₃x₂` (Theorem 2.6). -/
def tuckerX1 (p : E3) : ℝ := (K3 * p 0 - p 1) / (K3 - K2)

/-- Tucker's coordinate `x₂`. -/
def tuckerX2 (p : E3) : ℝ := (p 1 - K2 * p 0) / (K3 - K2)

/-- The closed grid cell `2⁻⁸[u − 1, u + 1] × 2⁻⁸[v − 1, v + 1]` in Tucker's `(x₁, x₂)` on
`{z = 27}`. -/
def cellBox (uv : ℤ × ℤ) : Set E3 :=
  {p | p 2 = 27 ∧ tuckerX1 p ∈ Icc (((uv.1 : ℝ) - 1) / 256) (((uv.1 : ℝ) + 1) / 256) ∧
    tuckerX2 p ∈ Icc (((uv.2 : ℝ) - 1) / 256) (((uv.2 : ℝ) + 1) / 256)}

/-- The closed double sector of Tucker angles `[a, b]` (degrees) in the tangent plane of
`{z = 27}`: `{t (cos θ, sin θ) : t ∈ ℝ, θ ∈ [a, b]}` in `(x₁, x₂)` (Theorem 2.6(iv)). -/
def cone (ab : ℝ × ℝ) : Set E3 :=
  {v | v 2 = 0 ∧ ∃ t θ : ℝ, θ ∈ Icc ab.1 ab.2 ∧
    tuckerX1 v = t * Real.cos (θ * Real.pi / 180) ∧ tuckerX2 v = t * Real.sin (θ * Real.pi / 180)}

/-- The interior of `cone ab` in the tangent plane: `t ≠ 0`, `θ ∈ (a, b)`. -/
def openCone (ab : ℝ × ℝ) : Set E3 :=
  {v | v 2 = 0 ∧ ∃ t θ : ℝ, t ≠ 0 ∧ θ ∈ Ioo ab.1 ab.2 ∧
    tuckerX1 v = t * Real.cos (θ * Real.pi / 180) ∧ tuckerX2 v = t * Real.sin (θ * Real.pi / 180)}

/-- The cell `uv` of `N_X`: `cellBox uv` in `N_R`, its `S`-image in `N_L`. -/
def box : Comp × (ℤ × ℤ) → Set E3
  | (Comp.R, uv) => cellBox uv
  | (Comp.L, uv) => symS '' cellBox uv

/-- The data of the final theorem that describe the section. -/
structure SecData where
  /-- The indices `(u, v)` of the 7259 grid cells `2⁻⁸[u − 1, u + 1] × 2⁻⁸[v − 1, v + 1]` (in
  Tucker's `(x₁, x₂)`) of `N_R = N ∩ {y < x}` (Theorem 2.6(i), Computation 2.8): the cells of
  Tucker's data file `ResultFile` (columns 1–2) that lie in `{y < x}`, and the `S`-images
  `(−u, −v)` of the cells of the file that lie in `{y > x}`. -/
  cells : Finset (ℤ × ℤ)
  /-- The cone angles `[a, b]` (degrees) of each cell: columns 6–7 of `ResultFile`, on the line of
  the cell or of its `S`-image (Theorem 2.6(iv), Remark 2.7(d)); a cell and its `S`-image
  carry the same cone. -/
  ang : ℤ × ℤ → ℝ × ℝ
  /-- Tucker's return map `R` on `N ∖ Γ`. -/
  R : E3 → E3
  /-- Its return time. -/
  τ : E3 → ℝ
  /-- The centre curve: the dyadic cubic spline `Y` of `certificates/h0/centre_curve.txt`
  (Definition 2.10). -/
  Y : ℝ → ℝ
  /-- The leaf-slope constants `L_r` of `certificates/h0/L_r.txt` (Computation 2.11). -/
  Lr : ℤ × ℤ → ℝ
  /-- `leafN p q`: `p` and `q` lie on one leaf of `N`, that is, on one connected component of
  the intersection of a leaf of `𝓕` with `N`, where `𝓕` is the trace on `{z = 27}` of the
  centre-stable foliation of the flow (Section 2.3, before Computation 2.9; Proposition 13.4). Mathlib has no foliations; this relation is a parameter,
  and what is used of it is stated in `StatementD` and `LeafSpaceConclusions`. -/
  leafN : E3 → E3 → Prop
  /-- The `x > 0` branch of `W^u(0)`, parametrised as an orbit of the flow. -/
  γu : ℝ → E3
  /-- The times of its downward hits on `{z = 27}`: `h_k = γu (th k)`. -/
  th : ℕ → ℝ

namespace SecData

variable (sd : SecData)

/-- `N_R` (`X = R`) and `N_L = S(N_R)`. -/
def N : Comp → Set E3
  | Comp.R => ⋃ uv ∈ sd.cells, cellBox uv
  | Comp.L => symS '' ⋃ uv ∈ sd.cells, cellBox uv

/-- `N = N_R ∪ N_L`. -/
def Nall : Set E3 := sd.N Comp.R ∪ sd.N Comp.L

/-- `Γ` (Theorem 2.6(ii), Remark 2.7(a)): the points of `N` whose orbit
tends to `0` with no downward crossing of `{z = 27}`. -/
def Γ (φ : ℝ → E3 → E3) : Set E3 :=
  {q ∈ sd.Nall | (∀ s > 0, ¬ DownCross φ q s) ∧ Tendsto (fun t => φ t q) atTop (𝓝 0)}

/-- Tucker's `Λ = ⋂_{n ≥ 0} Rⁿ(N)` (Theorem 2.6(iii)), `Rⁿ(N)` the image under `Rⁿ` of
its domain in `N`. -/
def Lam (φ : ℝ → E3 → E3) : Set E3 := ⋂ m, Rm sd.Nall (sd.Γ φ) sd.R m

/-- `t⁻ = h₁` (Computation 2.8). -/
def tm : E3 := sd.γu (sd.th 1)

/-- The derivative of the return map on the tangent plane of `{z = 27}`:
`DR(x)v = Dφ^τ(x)v + κ f(R x)`, `κ` making the `z`-component zero. -/
def DRet (φ : ℝ → E3 → E3) (x v : E3) : E3 :=
  fderiv ℝ (φ (sd.τ x)) x v -
    ((fderiv ℝ (φ (sd.τ x)) x v) 2 / (lorenz (φ (sd.τ x) x)) 2) • lorenz (φ (sd.τ x) x)

/-- `DRⁿ(x)v`. -/
def DRn (φ : ℝ → E3 → E3) : ℕ → E3 → E3 → E3
  | 0, _, v => v
  | n + 1, x, v => DRn φ n (sd.R x) (sd.DRet φ x v)

end SecData

/-! ## Tucker's return map -/

/-- **Hypothesis: Theorem 2.6** (Tucker, Section 2.1), in the readings of Remark 2.7:
* the symmetry `S` commutes with the flow;
* `R(q)` is the first downward crossing of `{z = 27}` by the forward orbit of `q ∈ N ∖ Γ`, at the
  time `τ(q) > 0`, and `R(N ∖ Γ) ⊂ N`;
* `Λ := ⋂ₙ Rⁿ(N)` equals `A ∩ N` (the reading `A ∩ Σ_T = Λ` of Remark 2.7(b),
  intersected with `N`);
* `R` is topologically transitive on `Λ` in the open-set sense, with the iterates defined (no
  point of the orbit segment in `Γ`);
* the cone field: if `x ∈ N_i ∖ Γ` and `R(x) ∈ N_k`, then `DR(x) C_i ⊂ C_k`; and `|DRⁿ(x)v| ≥ cλⁿ|v|` for `x ∈ N_i`, `v ∈ C_i` whenever `Rⁿ` is defined at `x`.
  Here `DR(x)v = Dφ^{τ(x)}(x)v + κ f(R x)`, with `κ` making the `z`-component zero, and `C_i` is
  the sector of `ResultFile`, columns 6–7.

Tucker's foliation, his locally eventually onto property and his one-dimensional map are not used;
neither is a trapping region containing `N` (Remark 2.7).

Not formalised: a published, computer-assisted theorem. -/
structure TuckerSection (φ : ℝ → E3 → E3) (Λ : Set E3) (sd : SecData) : Prop where
  sym_comm : ∀ t ≥ (0 : ℝ), ∀ p, φ t (symS p) = symS (φ t p)
  first_return : ∀ q ∈ sd.Nall \ sd.Γ φ, 0 < sd.τ q ∧ DownCross φ q (sd.τ q) ∧
    sd.R q = φ (sd.τ q) q ∧ ∀ s ∈ Ioo 0 (sd.τ q), ¬ DownCross φ q s
  R_maps : ∀ q ∈ sd.Nall \ sd.Γ φ, sd.R q ∈ sd.Nall
  Lam_eq : sd.Lam φ = Λ ∩ sd.Nall
  transitive : ∀ U V : Set E3, IsOpen U → IsOpen V → (U ∩ sd.Lam φ).Nonempty →
    (V ∩ sd.Lam φ).Nonempty → ∃ n : ℕ, ∃ x ∈ U ∩ sd.Lam φ,
      (∀ k < n, sd.R^[k] x ∉ sd.Γ φ) ∧ sd.R^[n] x ∈ V
  cone_inv : ∀ i k : Comp × (ℤ × ℤ), i.2 ∈ sd.cells → k.2 ∈ sd.cells →
    ∀ x ∈ box i \ sd.Γ φ, sd.R x ∈ box k →
      ∀ v ∈ cone (sd.ang i.2), sd.DRet φ x v ∈ cone (sd.ang k.2)
  cone_exp : ∃ c > (0 : ℝ), ∃ lam > (1 : ℝ), ∀ i : Comp × (ℤ × ℤ), i.2 ∈ sd.cells →
    ∀ x ∈ box i, ∀ v ∈ cone (sd.ang i.2), ∀ n : ℕ, (∀ k < n, sd.R^[k] x ∉ sd.Γ φ) →
      c * lam ^ n * ‖v‖ ≤ ‖sd.DRn φ n x v‖

/-! ## Certified computations -/

/-- The parametrised curve `γ` crosses `{z = 27}` downward and transversally at time `t`. -/
def CurveDownCross (γ : ℝ → E3) (t : ℝ) : Prop := (γ t) 2 = 27 ∧ (lorenz (γ t)) 2 < 0

/-- **Hypothesis: Computation 2.8 (the itinerary of the unstable manifold).** The
`x > 0` branch `γu` of `W^u(0)` (an orbit of `φ`, never `0`, tending to `0` backward, with `x > 0`
near `0`) has successive transversal downward crossings `h_k = γu (th k)`, `k = 1, …, 27`, of
`{z = 27}`, `h₁` the first; `h₁ ∈ {y < x}`, `h₂, …, h₂₆ ∈ {y > x}`, `h₂₇ ∈ {y < x}`;
`N_R ⊂ {y < x}`, `N_L ⊂ {y > x}`; `N ⊂ {xy < 72}`; `h₁, …, h₂₇ ∈ N` and `R(h_k) = h_{k+1}` for
`1 ≤ k ≤ 26`; `N_R` is homeomorphic to the closed unit disc; `N_R` has 7259 cells.

A certified computation in interval arithmetic (Part III); it is not replayed in Lean. -/
structure Itinerary (φ : ℝ → E3 → E3) (sd : SecData) : Prop where
  orbit : ∀ s, ∀ t ≥ (0 : ℝ), φ t (sd.γu s) = sd.γu (s + t)
  to_zero : Tendsto sd.γu atBot (𝓝 0)
  ne_zero : ∀ s, sd.γu s ≠ 0
  x_pos : ∀ᶠ s in atBot, 0 < (sd.γu s) 0
  hit : ∀ k, 1 ≤ k → k ≤ 27 → CurveDownCross sd.γu (sd.th k)
  first : ∀ t < sd.th 1, ¬ CurveDownCross sd.γu t
  succ : ∀ k, 1 ≤ k → k < 27 → sd.th k < sd.th (k + 1) ∧
    ∀ t ∈ Ioo (sd.th k) (sd.th (k + 1)), ¬ CurveDownCross sd.γu t
  h1 : (sd.γu (sd.th 1)) 1 < (sd.γu (sd.th 1)) 0
  h2_26 : ∀ k, 2 ≤ k → k ≤ 26 → (sd.γu (sd.th k)) 0 < (sd.γu (sd.th k)) 1
  h27 : (sd.γu (sd.th 27)) 1 < (sd.γu (sd.th 27)) 0
  NR_side : ∀ p ∈ sd.N Comp.R, p 1 < p 0
  NL_side : ∀ p ∈ sd.N Comp.L, p 0 < p 1
  N_xy : ∀ p ∈ sd.Nall, p 0 * p 1 < 72
  hits_mem : ∀ k, 1 ≤ k → k ≤ 27 → sd.γu (sd.th k) ∈ sd.Nall
  R_hits : ∀ k, 1 ≤ k → k < 27 → sd.R (sd.γu (sd.th k)) = sd.γu (sd.th (k + 1))
  NR_disc : Nonempty (sd.N Comp.R ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  cells_card : sd.cells.card = 7259

/-- **Hypothesis: Computation 2.9 (statement (D)).** For `j = 9, 10, 11` there is
`q ∈ Λ ∩ N_R`, `q ∉ Γ`, such that `R(q) ∈ N_L` lies on the leaf of `N_L` through `h_{j+1}`
(`leafN`).

A certified computation in interval arithmetic, with a deduction in plane topology (Part III); it
is not replayed in Lean. -/
def StatementD (φ : ℝ → E3 → E3) (sd : SecData) : Prop :=
  ∀ j, 9 ≤ j → j ≤ 11 → ∃ q ∈ sd.Lam φ ∩ sd.N Comp.R, q ∉ sd.Γ φ ∧ sd.R q ∈ sd.N Comp.L ∧
    sd.leafN (sd.R q) (sd.γu (sd.th (j + 1)))

/-- `x_a′ = −87269/16384` (Definition 2.10). -/
def xa : ℝ := -87269 / 16384

/-- `x_b′ = 127673/16384` (Definition 2.10). -/
def xb : ℝ := 127673 / 16384

/-- The transversal `X̄_R = {(x, Y(x)) : x ∈ [x_a′, x_b′]}` on `{z = 27}`, parametrised by `x`, and
`X̄_L = S X̄_R`, parametrised by the `x` of its `S`-preimage (Definition 2.10). -/
def xbar (Y : ℝ → ℝ) : Comp → ℝ → E3
  | Comp.R, s => !₂[s, Y s, 27]
  | Comp.L, s => symS !₂[s, Y s, 27]

/-- The sheared coordinate `η = y − Y(x)` (Definition 2.10). -/
def eta (Y : ℝ → ℝ) (p : E3) : ℝ := p 1 - Y (p 0)

/-- **Hypothesis: Computation 2.11.** For every cell `r = (u, v)` of `N_R` and every `x` in
its `x`-range `[(u + v − 2)/256, (u + v + 2)/256]`, every non-zero tangent vector `(dx, dy)` of
`{z = 27}` outside the open cone of `r` has `|dx| < L_r |dη|`, `dη = dy − Y′(x) dx`; and
`X̄_R ⊂ N_R`. (The first clause of Computation 2.11, `(1, Y′(x))` in the interior of `C_r`,
follows, since `(1, Y′(x))` is non-zero and has `dη = 0`; it is not stated separately.)

A certified computation in exact rational and interval arithmetic (Part III); it is not replayed
in Lean. -/
def A1 (sd : SecData) : Prop :=
  (∀ uv ∈ sd.cells, ∀ x ∈ Icc (((uv.1 : ℝ) + uv.2 - 2) / 256) (((uv.1 : ℝ) + uv.2 + 2) / 256),
    ∀ v : E3, v 2 = 0 → v ≠ 0 → v ∉ openCone (sd.ang uv) →
      |v 0| < sd.Lr uv * |v 1 - deriv sd.Y x * v 0|) ∧
  ∀ s ∈ Icc xa xb, xbar sd.Y Comp.R s ∈ sd.N Comp.R

/-- The sheared box `B_L(w) = {(x, η) : |x − x_w| ≤ L|η_w|, η between 0 and η_w}` on `{z = 27}`. -/
def shearBox (Y : ℝ → ℝ) (w : E3) (L : ℝ) : Set E3 :=
  {p | p 2 = 27 ∧ |p 0 - w 0| ≤ L * |eta Y w| ∧ eta Y p ∈ uIcc 0 (eta Y w)}

/-- The one-step pull-back leaf-slope bound `L` on the cell `uv` of `N_R`: for every `z` of the
cell with `z ∉ Γ`, every cell `r′` of `N` containing `R(z)` and every non-zero tangent vector
`v = (dx, dy)` at `z` with `DR(z)v` outside the open cone of `r′`, `|dx| < L |dη|`,
`dη = dy − Y′(x(z)) dx`. -/
def PullbackBound (φ : ℝ → E3 → E3) (sd : SecData) (uv : ℤ × ℤ) (L : ℝ) : Prop :=
  ∀ z ∈ cellBox uv \ sd.Γ φ, ∀ k : Comp × (ℤ × ℤ), k.2 ∈ sd.cells → sd.R z ∈ box k →
    ∀ v : E3, v 2 = 0 → v ≠ 0 → sd.DRet φ z v ∉ openCone (sd.ang k.2) →
      |v 0| < L * |v 1 - deriv sd.Y (z 0) * v 0|

/-- **Hypothesis: Computation 2.12 (sheared boxes).** There are `δ, m > 0` such that for
every `w ∈ R(X̄_R ∖ Γ) ∪ R(X̄_L ∖ Γ)` and for `w = t⁻`, with `w′ = w` if `w ∈ N_R` and `w′ = S w`
otherwise (the `S`-image of the statement for `N_L`), there is `L > 0` such that: on every cell
`uv` of `N_R` that meets the sheared box `B_L(w′)`, `L_uv ≤ L` or `L` is a one-step pull-back bound
(`PullbackBound`); the closed `δ`-neighbourhood of `B_L(w′)` in `{z = 27}` lies in `N_R`; and the
`x`-range of `B_L(w′)` lies in `[x_a′ + m, x_b′ − m]`.

A certified computation in interval arithmetic (Part III); it is not replayed in Lean. -/
def A2 (φ : ℝ → E3 → E3) (sd : SecData) : Prop :=
  open Classical in
  ∃ δ > (0 : ℝ), ∃ m > (0 : ℝ), ∀ w : E3,
    ((∃ X : Comp, ∃ s ∈ Icc xa xb, xbar sd.Y X s ∉ sd.Γ φ ∧ w = sd.R (xbar sd.Y X s)) ∨ w = sd.tm) →
    let w' := if w ∈ sd.N Comp.R then w else symS w
    ∃ L > (0 : ℝ),
      (∀ uv ∈ sd.cells, (cellBox uv ∩ shearBox sd.Y w' L).Nonempty →
        sd.Lr uv ≤ L ∨ PullbackBound φ sd uv L) ∧
      (∀ p : E3, p 2 = 27 → infDist p (shearBox sd.Y w' L) ≤ δ → p ∈ sd.N Comp.R) ∧
      (∀ p ∈ shearBox sd.Y w' L, p 0 ∈ Icc (xa + m) (xb - m))

/-- **Hypothesis: Computation 2.13.** `X̄_R ∩ Γ` is exactly one point.

A certified computation in interval arithmetic (Part III); it is not replayed in Lean. -/
def A3 (φ : ℝ → E3 → E3) (sd : SecData) : Prop :=
  ∃! s, s ∈ Icc xa xb ∧ xbar sd.Y Comp.R s ∈ sd.Γ φ

/-- **Hypothesis: Computation 2.14.** `W^{ss}(0) ∩ cl N = ∅`, with `W^{ss}(0)` the strong
stable set of `0` at rate `3` (the strong stable manifold of `0` is its strong stable set at any
rate strictly between `β = 8/3` and `|λ_ss| ≈ 22.83`). (`N` is compact, so `cl N = N`.)

A certified computation in interval arithmetic (Part III); it is not replayed in Lean. -/
def A4 (φ : ℝ → E3 → E3) (sd : SecData) : Prop :=
  strongStable φ 3 0 ∩ sd.Nall = ∅

/-- The conjunction of the published theorems, the standard results and the certified
computations (Section 2): `SingularHyperbolic`, `PhysicalMeasure`, `SRBUniqueness`,
`FlowAndLyapunov`, `TuckerSection`, `Itinerary`, `StatementD`, `A1`–`A4`. The steps that are not
formalised are implications from these. -/
def Inputs (φ : ℝ → E3 → E3) (Λ : Set E3) (μ : ProbabilityMeasure E3) (V : E3 → ℝ) (c₀ : ℝ)
    (sd : SecData) : Prop :=
  SingularHyperbolic φ Λ ∧ PhysicalMeasure φ Λ μ ∧ SRBUniqueness φ Λ μ ∧ FlowAndLyapunov φ Λ V c₀ ∧ TuckerSection φ Λ sd ∧ Itinerary φ sd ∧ StatementD φ sd ∧
    A1 sd ∧ A2 φ sd ∧ A3 φ sd ∧ A4 φ sd

/-! ## The leaf space of `N*` (Proposition 14.7) -/

/-- `N*_X`: the union of the leaves of `N_X` that meet `X̄_X` (Section 14). -/
def Nst (sd : SecData) (X : Comp) : Set E3 :=
  {p ∈ sd.N X | ∃ s ∈ Icc xa xb, sd.leafN p (xbar sd.Y X s)}

/-- The leaf coordinate on `N*` and the induced map (Proposition 14.7):
`coord p ∈ [x_a′, x_b′]` is the parameter of the point where the leaf of `p` meets `X̄_X`;
`J_X = [x_a′, x_b′]`; `0_X` is the coordinate of `Γ ∩ N*_X`; `g(X, y) = (gc X (y > 0_X), gf X y)`,
`gd = g′`; `up X` says on which side of `0_X` the component `J_X^+` of
Proposition 14.7(iii) lies: `J_X^+ = {y > 0_X}` if `up X = true`, `J_X^+ = {y < 0_X}` if
`up X = false`. These are parameters of the final theorem. -/
structure LeafData where
  coord : E3 → ℝ
  zero : Comp → ℝ
  gc : Comp → Bool → Comp
  gf : Comp → ℝ → ℝ
  gd : Comp → ℝ → ℝ
  up : Comp → Bool

/-- The induced map of `ld` on `J = [x_a′, x_b′] ⊔ [x_a′, x_b′]`. -/
def LeafData.toMap (ld : LeafData) : LeafMap := ⟨xa, xb, ld.zero, ld.gc, ld.gf, ld.gd⟩

/-- **The conclusions of Proposition 14.7 (the leaf space)** for the leaf data `ld`
of `N*`, in the clauses the formalised part of the proof uses:
* from (ii): `N*_X` is closed; `R(N* ∖ Γ) ⊂ N*`; `Λ ⊂ N*`;
* from (i): `coord` is the leaf projection to `J_X ≅ X̄_X`: `coord p ∈ J_X` and the leaf of `p`
  meets `X̄_X` at the point with parameter `coord p`; two points of `N*_X` lie on one leaf of `N`
  iff they have the same `coord`; `coord(N*_X) = J_X`; `coord` is continuous on `N*_X`;
* from (iii): `Γ ∩ N*_X` is the single leaf `0_X`, interior to `J_X`; `g = ℓ ∘ R`, where `R` maps
  the leaves of each side of `0_X` into one component, `N*_{gc X b}` for the side `b`; the side
  `J_X^+` (given by `ld.up X`) is mapped into `N*_R` and the side `J_X^-` into `N*_L`; `g` is `C¹`
  with `g′ ≠ 0` on a neighbourhood of every regular leaf (at an endpoint of `J_X` this asks for a
  `C¹` extension of `g` to an open interval, which exists by the one-sided derivatives of
  Proposition 14.7(iii), since `gf` is not constrained outside `J_X`); and the cusp limits
  `g(y) → ℓ(t⁻)` as `y → 0_X` in `J_X^+` and `g(y) → ℓ(t⁺)` as `y → 0_X` in `J_X^-`.
Which side of `0_X` is `J_X^+` is not fixed; it is the datum `ld.up X`. The clauses of
Proposition 14.7 not listed (leaves are arcs, `Λ` on both sides of `0_X`, (iv)) are not
used by the formalised proofs; the point form is `StepPointForm`. -/
structure LeafSpaceConclusions (φ : ℝ → E3 → E3) (Λ : Set E3) (sd : SecData) (ld : LeafData) :
    Prop where
  Nst_closed : ∀ X, IsClosed (Nst sd X)
  coord_mem : ∀ X, ∀ p ∈ Nst sd X, ld.coord p ∈ Icc xa xb ∧ sd.leafN p (xbar sd.Y X (ld.coord p))
  leaf_iff : ∀ X, ∀ p ∈ Nst sd X, ∀ q ∈ Nst sd X, sd.leafN p q ↔ ld.coord p = ld.coord q
  J_image : ∀ X, ld.coord '' Nst sd X = Icc xa xb
  coord_cont : ∀ X, ContinuousOn ld.coord (Nst sd X)
  Γ_eq : ∀ X, ∀ p ∈ Nst sd X, p ∈ sd.Γ φ ↔ ld.coord p = ld.zero X
  zero_mem : ∀ X, ld.zero X ∈ Ioo xa xb
  R_maps : ∀ X, ∀ p ∈ Nst sd X, p ∉ sd.Γ φ →
    sd.R p ∈ Nst sd (ld.gc X (decide (ld.zero X < ld.coord p))) ∧
      ld.coord (sd.R p) = ld.gf X (ld.coord p)
  Lam_sub : sd.Lam φ ⊆ Nst sd Comp.R ∪ Nst sd Comp.L
  g_C1 : ∀ X, ∀ y ∈ Icc xa xb, y ≠ ld.zero X → ∃ ε > 0,
    ContinuousOn (ld.gd X) (ball y ε) ∧
      ∀ u ∈ ball y ε, HasDerivAt (ld.gf X) (ld.gd X u) u ∧ ld.gd X u ≠ 0
  cusp_plus : ∀ X, ld.gc X (ld.up X) = Comp.R ∧
    Tendsto (ld.gf X) (𝓝[LeafMap.sideSet (ld.zero X) (ld.up X)] (ld.zero X))
      (𝓝 (ld.coord sd.tm))
  cusp_minus : ∀ X, ld.gc X (!ld.up X) = Comp.L ∧
    Tendsto (ld.gf X) (𝓝[LeafMap.sideSet (ld.zero X) (!ld.up X)] (ld.zero X))
      (𝓝 (ld.coord (symS sd.tm)))

/-- The leaf `(X, y)` meets `Λ`. -/
def MeetsΛ (Λ : Set E3) (sd : SecData) (ld : LeafData) (X : Comp) (y : ℝ) : Prop :=
  ∃ p ∈ Nst sd X ∩ Λ, ld.coord p = y

/-! ## Steps of the proof that are not formalised -/

/-- **Hypothesis: the leaf space** (Proposition 14.7, with Section 13 and Section 14). Under `Inputs`, the leaf data `ld` of `N*` satisfy
`LeafSpaceConclusions`.

Not formalised: the argument is about the trace foliation `𝓕` (leaf topology, `C¹` foliation
charts, holonomy along leaf arcs, Arzelà–Ascoli limits of leaf arcs); Mathlib has no foliations,
and the leaf relation itself (`SecData.leafN`) is a parameter. -/
def StepLeafSpace (φ : ℝ → E3 → E3) (Λ : Set E3) (μ : ProbabilityMeasure E3) (V : E3 → ℝ)
    (c₀ : ℝ) (sd : SecData) (ld : LeafData) : Prop :=
  Inputs φ Λ μ V c₀ sd → LeafSpaceConclusions φ Λ sd ld

/-- **Hypothesis: Proposition 12.3 (the point form of the cusp limit).** Under
`Inputs`: if `x_k ∈ N ∖ Γ` and `x_k → x ∈ Γ`, every cluster point of `R(x_k)` is `t⁻` or
`t⁺ = S t⁻`.

Not formalised: the proof uses the Hartman–Grobman theorem at the hyperbolic equilibrium `0`,
which is not in Mathlib. -/
def StepPointForm (φ : ℝ → E3 → E3) (Λ : Set E3) (μ : ProbabilityMeasure E3) (V : E3 → ℝ)
    (c₀ : ℝ) (sd : SecData) : Prop :=
  Inputs φ Λ μ V c₀ sd → ∀ (xs : ℕ → E3) (x z : E3), (∀ k, xs k ∈ sd.Nall \ sd.Γ φ) →
    Tendsto xs atTop (𝓝 x) → x ∈ sd.Γ φ → MapClusterPt z atTop (sd.R ∘ xs) →
      z = sd.tm ∨ z = symS sd.tm

/-- **Hypothesis: Lemma 15.4 (eventual expansion in the leaf space)**, with Lemma 15.1, Lemma 15.2, Lemma 15.3 and Lemma 14.8. Under `Inputs` and
`LeafSpaceConclusions`, the induced map of `N*` is eventually expanding (`LeafMap.Expanding`).

Not formalised: the proof uses Liouville's formula and the factorisation of volume along the
invariant flag `E^s ⊂ E^s ⊕ ℝf`, and the identity `ℓ̃ ∘ R̃ⁿ = g̃ⁿ ∘ ℓ̃` for holonomies of `𝓕`
(Lemma 14.8); Mathlib has no foliations and no calculus of invariant bundles. -/
def StepExpansion (φ : ℝ → E3 → E3) (Λ : Set E3) (μ : ProbabilityMeasure E3) (V : E3 → ℝ)
    (c₀ : ℝ) (sd : SecData) (ld : LeafData) : Prop :=
  Inputs φ Λ μ V c₀ sd → LeafSpaceConclusions φ Λ sd ld → ld.toMap.Expanding

/-- The set `J_b` of Section 16 (Lemma 16.6): `y ∈ J_b` (in the component
`X`) if on some neighbourhood `W` of `y`, almost every point lies in `D` and has `|ψ| ≤ C`. -/
def Jb (D : Set (Comp × ℝ)) (ψ : Comp × ℝ → ℝ) (X : Comp) (y : ℝ) : Prop :=
  ∃ W ∈ 𝓝 y, ∃ C : ℝ, volume {u ∈ W | (X, u) ∉ D ∨ C < |ψ (X, u)|} = 0

/-- **The function `ψ` on the leaf space** (Section 16): what the proof of
Proposition 5.1 (Section 5), under its contradiction hypothesis
`W_n(s; φ^T) ≥ 1` for all `n`, and Section 16, under the configuration that
Proposition 4.15 excludes, produce on the leaf space of `N*`: a set `D` of leaves (in the
paper, `𝒴`, the leaves through typical points) and the function `ψ` on it, with
* the transformation rule (Lemma 16.5): for `y ∈ D` regular, `g(y) ∈ D` and
  `ψ(g y) = (ψ y − r′(y)) / g′(y)`, with `r′` locally bounded near every regular leaf;
* Lemma 16.9: an open interval of leaves of `J_X`, all meeting `Λ`, almost all in `D`, with
  `|ψ| ≤ C` almost everywhere;
* the blow-up at the singular leaf (Lemma 16.10 and its consequence in
  Section 16), on the side `J_Z^+` of `0_Z` (given by `ld.up Z`), for each `Z`: for all
  `C, M` there is `δ > 0` such that `y ∈ D`, `y ∈ J_Z^+` with `|y − 0_Z| < δ`, and `|ψ y| ≤ C`
  imply `|ψ (g y)| ≥ M`. -/
structure PsiData (Λ : Set E3) (sd : SecData) (ld : LeafData) : Prop where
  out : ∃ (D : Set (Comp × ℝ)) (ψ : Comp × ℝ → ℝ) (r' : Comp → ℝ → ℝ),
    (∀ q ∈ D, q.2 ∈ Icc xa xb) ∧
    (∀ X y, (X, y) ∈ D → y ≠ ld.zero X →
      ld.toMap.g (X, y) ∈ D ∧ ψ (ld.toMap.g (X, y)) = (ψ (X, y) - r' X y) / ld.gd X y) ∧
    (∀ X, ∀ y ∈ Icc xa xb, y ≠ ld.zero X → ∃ W ∈ 𝓝 y, ∃ K : ℝ,
      ∀ u ∈ W, (X, u) ∈ D → |r' X u| ≤ K) ∧
    (∃ (X : Comp) (a b C : ℝ), a < b ∧ Ioo a b ⊆ Icc xa xb ∧
      (∀ y ∈ Ioo a b, MeetsΛ Λ sd ld X y) ∧
      volume {u ∈ Ioo a b | (X, u) ∉ D ∨ C < |ψ (X, u)|} = 0) ∧
    (∀ (Z : Comp) (C M : ℝ), ∃ δ > 0, ∀ y, (Z, y) ∈ D → y ∈ sideI (ld.zero Z) δ (ld.up Z) →
      |ψ (Z, y)| ≤ C → M ≤ |ψ (ld.toMap.g (Z, y))|)

/-- **Hypothesis: the transversality argument up to the function `ψ`** (Section 5, Lemma 5.3, Lemma 5.4, Lemma 5.5; Section 16,
Lemma 16.5, Lemma 16.7, Lemma 16.8, Lemma 16.9, Lemma 16.10). `W n`
stands for the transversality constant `W_n(s; φ^T)` of Section 4 for the chosen
`T`, `s` and discs; it is a parameter of the final theorem. Under `Inputs`, `LeafSpaceConclusions`
and `W n ≥ 1` for all `n`, the data of `PsiData` exist. With `false_of_psiData` this gives
Proposition 5.1 (`transversality`).

Not formalised: the proof uses Abramov–Rokhlin, Ruelle's inequality, Oseledets, Pesin unstable
manifolds and the conditional entropy calculus of stationary processes, none of which is in
Mathlib, and the construction of the chain (discs, plaques, the operator `𝓛_F`), which needs the
`C^{1+α}` stable foliation (Proposition 4.5). -/
def StepTransversality (φ : ℝ → E3 → E3) (Λ : Set E3) (μ : ProbabilityMeasure E3) (V : E3 → ℝ)
    (c₀ : ℝ) (sd : SecData) (ld : LeafData) (W : ℕ → ℝ) : Prop :=
  Inputs φ Λ μ V c₀ sd → LeafSpaceConclusions φ Λ sd ld → (∀ n, 1 ≤ W n) →
    PsiData Λ sd ld

/-- **Hypothesis: the null set in the proof of Lemma 10.5.** Under `Inputs`: for any family
`ν h` whose `Φ_h`-basins contain Lebesgue-a.e. point of `U = {V ≤ c}` for all small `h > 0`, every
weak-* cluster point `μ′` of `ν h` as `h → 0⁺` gives full mass to the basin of `μ` for the flow.
(In the proof of Lemma 10.5: the set of `x ∈ U` whose flow averages do not tend to `μ` is
Lebesgue-null by Theorem 2.4 and plaque-saturated, so it is `μ′`-null.) The rest of
Lemma 10.5 is proved in `LorenzMap/Convergence.lean` and `LorenzMap/FlowApprox.lean` and
assembled in `LorenzMap/Main.lean`.

Not formalised: `μ′(A) = 0` is proved through the limit of the joint laws of `(x_k, p_k)` of the
chain on discs, plaque saturation, and the uniform `H^s` density bound of Corollary 8.1,
which rests on Proposition 7.1 (a Lasota–Yorke inequality in the fractional Sobolev space
`H^s`, not in Mathlib) and on the `C^{1+α}` stable foliation of `F_h` (Proposition 4.5). -/
def StepConvergence (φ : ℝ → E3 → E3) (Λ : Set E3) (μ : ProbabilityMeasure E3) (V : E3 → ℝ)
    (c₀ : ℝ) (sd : SecData) (c : ℝ) : Prop :=
  Inputs φ Λ μ V c₀ sd → ∀ ν : ℝ → ProbabilityMeasure E3,
    (∃ h₁ > 0, ∀ h, 0 < h → h < h₁ →
      ∀ᵐ x ∂(volume.restrict {x | V x ≤ c}), x ∈ basin (rk4 h) (ν h)) →
    ∀ μ' : ProbabilityMeasure E3, MapClusterPt μ' (𝓝[>] 0) ν →
      (μ' : Measure E3) (flowBasin φ μ)ᶜ = 0

end LorenzMap
