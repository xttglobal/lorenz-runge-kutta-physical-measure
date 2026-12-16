/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LorenzMap.Hypotheses

/-!
# The chain on discs, and the hypotheses on it

For `F = F_h = Φ_h^{⌊T/h⌋}` (and `F₀ = φ^T`), Section 4 defines a Markov chain on
finitely many discs transverse to the stable direction (Proposition 4.6) and its transfer
operator `𝓛_F`. This file defines them concretely and states, as hypotheses, the inputs from which
`LorenzMap/Statistics.lean` proves Lemma 10.3 (Lebesgue-a.e. `x ∈ U` is `F_h`-generic for
`μ_h`):

* `StepCesaro`: Corollary 8.1, with the `H^s` norm defined concretely (Gagliardo seminorm,
  `ChainData.HsNormSq`);
* `StepZeroOne`: Proposition 9.3, the zero–one law;
* `StepSaturatedNull`: Lemma 4.12 for `F_h`: a plaque-saturated Lebesgue-null set meets
  the discs in an area-null set;
* `StepChain`: the parts of Proposition 4.5, Proposition 4.6 and Proposition 4.7(a) that the proof of
  Lemma 10.3 uses (`ChainSetting`);
* `BirkhoffPointwise`: Birkhoff's pointwise ergodic theorem for bounded continuous observables
  (a standard theorem, not in Mathlib).

## Encoding

* A state is `(j, p)` with `p ∈ D_j′` in the planar chart of the disc `D_j` (`ChainData.chart j`
  parametrises `D_j`; `ChainData.Dp j` is `D_j′` in that chart). The area measure `dA` on states
  is counting measure on `j` times Lebesgue measure on `ℝ²`, restricted to `{(j, p) | p ∈ D_j′}`.
* `ChainData.proj h j` is the projection `h_j^{F_h}` along `F_h`-plaques to `D_j`, in the chart of
  `D_j`; `ChainData.plaque h x y` means `y ∈ W^s_{F_h,4ε}(x)` (the piece of length `4ε` of the
  `F_h`-plaque through `x`, so `y` at plaque distance `≤ 2ε` from `x`).
* From state `p` the chain moves to `G_j(p) = h_j(F p)` with probability `θ_j(F p)` (`step`).
* `𝓛_F` (`transfer`) is the action on densities: `𝓛_F u` is the density, with respect to `dA`, of
  the image under one step of the measure `u dA` (positive and negative parts separately). When the
  `G_j` are local diffeomorphisms this is a.e. the formula of Section 4,
  `𝓛_F u(q) = Σ_j Σ_{G_j(p) = q} θ_j(F p) u(p) / |det DG_j(p)|`; that agreement is not proved here,
  and no proof in this development uses the formula.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace LorenzMap

/-- Planar coordinates on the discs. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The map `F_h = Φ_h^{⌊T/h⌋}` for `h ≠ 0`, and `F₀ = φ^T`. -/
def Fh (φ : ℝ → E3 → E3) (T h : ℝ) : E3 → E3 :=
  if h = 0 then φ T else (rk4 h)^[⌊T / h⌋₊]

lemma Fh_of_ne {φ : ℝ → E3 → E3} {T h : ℝ} (hh : h ≠ 0) : Fh φ T h = (rk4 h)^[⌊T / h⌋₊] := by
  simp [Fh, hh]

/-- The data of the chain on discs of Section 4, for the family `F_h`:
the number `J` of discs, the planar parametrisation `chart j` of `D_j`, the smaller disc `D_j′`
in that chart (`Dp j`), the partition of unity `θ_j`, the plaque projections `h_j^{F_h}` (`proj h j`,
in the chart of `D_j`) and the plaque relation `plaque h x y` (`y ∈ W^s_{F_h,4ε}(x)`). These are
parameters; their properties are the hypotheses `StepChain`, `StepSaturatedNull`. -/
structure ChainData where
  J : ℕ
  chart : Fin J → E2 → E3
  Dp : Fin J → Set E2
  θ : Fin J → E3 → ℝ
  proj : ℝ → Fin J → E3 → E2
  plaque : ℝ → E3 → E3 → Prop

namespace ChainData

variable (cd : ChainData)

/-- States of the chain: `(j, p)`, `p` in the planar chart of `D_j`. -/
abbrev St := Fin cd.J × E2

/-- The point of `ℝ³` of a state. -/
def emb (st : cd.St) : E3 := cd.chart st.1 st.2

/-- `𝒟′ = ⊔_j D_j′`, as a set of states. -/
def Dset : Set cd.St := {st | st.2 ∈ cd.Dp st.1}

/-- The area measure `dA` on `𝒟′`. -/
def area : Measure cd.St :=
  ((Measure.count : Measure (Fin cd.J)).prod (volume : Measure E2)).restrict cd.Dset

instance : SigmaFinite cd.area := by unfold area; infer_instance

/-- From a point `b = F p` the chain moves to the state `(j, h_j(b))` with probability `θ_j(b)`. -/
def stepFrom (h : ℝ) (b : E3) : Measure cd.St :=
  ∑ j, ENNReal.ofReal (cd.θ j b) • Measure.dirac (j, cd.proj h j b)

/-- One step of the chain of `F` from the state `st`. -/
def step (F : E3 → E3) (h : ℝ) (st : cd.St) : Measure cd.St := cd.stepFrom h (F (cd.emb st))

/-- The transfer operator `𝓛_F` on densities with respect to `dA`: `𝓛_F u` is the density of
the image under one step of `u⁺ dA`, minus that of `u⁻ dA`. -/
def transfer (F : E3 → E3) (h : ℝ) (u : cd.St → ℝ) : cd.St → ℝ := fun st =>
  (((cd.area.withDensity fun s => ENNReal.ofReal (u s)).bind (cd.step F h)).rnDeriv
      cd.area st).toReal -
    (((cd.area.withDensity fun s => ENNReal.ofReal (-u s)).bind (cd.step F h)).rnDeriv
      cd.area st).toReal

/-- A function on `𝒟′`, on the disc `j`, in its planar chart, extended by `0` off `D_j′`. -/
def ext0 (v : cd.St → ℝ) (j : Fin cd.J) : E2 → ℝ := (cd.Dp j).indicator fun x => v (j, x)

/-- `‖v‖²_{H^s} = ‖v‖²_{L²} + [v]²` with the Gagliardo seminorm
`[v]² = ∬ |v(x) − v(y)|² |x − y|^{−2−2s} dx dy` on `ℝ²`, summed over the discs
(Section 4). -/
def HsNormSq (s : ℝ) (v : cd.St → ℝ) : ℝ≥0∞ :=
  ∑ j, ((∫⁻ x, ENNReal.ofReal (cd.ext0 v j x ^ 2)) +
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((cd.ext0 v j x - cd.ext0 v j y) ^ 2 * ‖x - y‖ ^ (-2 - 2 * s)))

/-- `A ⊂ U` is plaque-saturated for `F_h` (Section 4): `x ∈ A`, `y ∈ U`,
`y ∈ W^s_{F_h,4ε}(x)` imply
`y ∈ A`. -/
def Saturated (h : ℝ) (U A : Set E3) : Prop :=
  A ⊆ U ∧ ∀ x ∈ A, ∀ y ∈ U, cd.plaque h x y → y ∈ A

end ChainData

/-- The parts of Proposition 4.5 (plaques), Proposition 4.6 (discs, `θ_j`, plaque projections) and
Proposition 4.7(a) (shadowing) that the proof of Lemma 10.3 uses, for one map `F = F_h` on the
region `U`:
* the discs: `chart j` continuous, `D_j′` compact, `D_j′ ⊂ U`;
* `θ_j ≥ 0` continuous, `Σ_j θ_j = 1` on `F(U)` (`F(U) ⊂ U₂`, Proposition 4.6(iv)(a));
* `h_j^{F}` measurable; a step from `F x`, `x ∈ U`, lands in `D_j′` on the plaque of `F x`
  (`h_j(supp θ_j) ⊂ D_j′`, `supp θ_j` within plaque distance `ε` of `D_j′`);
* Proposition 4.7(a) in its one-step form: a state on the plaque of `x` at distance `≤ 2ε`
  moves to a state on the plaque of `F x` at distance `≤ 2ε`;
* the set of pairs `(x, p)` with `p` on the plaque of `x` (`≤ 2ε`) is closed (plaques vary
  continuously);
* plaques are contracted: points on one plaque have asymptotic `F`-orbits;
* nonsingularity: the first step from Lebesgue-a.e. `x ∈ U`, and a step from `dA`-a.e. state, hit
  a `dA`-null set with probability `0` (`h_j ∘ F` is a submersion, `G_j` a local diffeomorphism). -/
structure ChainSetting (cd : ChainData) (F : E3 → E3) (h : ℝ) (U : Set E3) : Prop where
  chart_cont : ∀ j, Continuous (cd.chart j)
  Dp_compact : ∀ j, IsCompact (cd.Dp j)
  θ_cont : ∀ j, Continuous (cd.θ j)
  θ_nonneg : ∀ j x, 0 ≤ cd.θ j x
  proj_meas : ∀ j, Measurable (cd.proj h j)
  disc_sub : ∀ st ∈ cd.Dset, cd.emb st ∈ U
  θ_sum : ∀ x ∈ U, ∑ j, cd.θ j (F x) = 1
  first : ∀ x ∈ U, ∀ j, cd.θ j (F x) ≠ 0 →
    (j, cd.proj h j (F x)) ∈ cd.Dset ∧ cd.plaque h (F x) (cd.chart j (cd.proj h j (F x)))
  shadow : ∀ x ∈ U, ∀ st ∈ cd.Dset, cd.plaque h x (cd.emb st) → ∀ j,
    cd.θ j (F (cd.emb st)) ≠ 0 → cd.plaque h (F x) (cd.chart j (cd.proj h j (F (cd.emb st))))
  carrier_closed :
    IsClosed {q : E3 × cd.St | q.1 ∈ U ∧ q.2 ∈ cd.Dset ∧ cd.plaque h q.1 (cd.emb q.2)}
  contract : ∀ x ∈ U, ∀ y ∈ U, cd.plaque h x y →
    Tendsto (fun k => dist (F^[k] x) (F^[k] y)) atTop (𝓝 0)
  ns_first : ∀ B, MeasurableSet B → cd.area B = 0 →
    ∀ᵐ x ∂(volume.restrict U), cd.stepFrom h (F x) B = 0
  ns_step : ∀ B, MeasurableSet B → cd.area B = 0 → ∀ᵐ st ∂cd.area, cd.step F h st B = 0

/-- **Hypothesis: the setting of the chain on discs** (Proposition 4.5, Proposition 4.6 and
Proposition 4.7(a)). Under `Inputs`, for small `h` the data `cd` satisfy `ChainSetting` for `F_h` on
`U = {V ≤ c}`.

Not formalised: it needs the `C^{1+α}` stable foliation of `F_h` (Proposition 4.5, a graph
transform), its plaques, plaque projections and holonomies, their continuity in the base point and
the change-of-variables formula for the `C¹` submersions `h_j ∘ F_h`; Mathlib has no foliations. -/
def StepChain (φ : ℝ → E3 → E3) (Λ : Set E3) (μ : ProbabilityMeasure E3) (V : E3 → ℝ)
    (c₀ : ℝ) (sd : SecData) (c T : ℝ) (cd : ChainData) : Prop :=
  Inputs φ Λ μ V c₀ sd → ∃ h₀ > 0, ∀ h, 0 < h → h < h₀ →
    ChainSetting cd (Fh φ T h) h {x | V x ≤ c}

/-- **Hypothesis: Lemma 4.12 for `F_h`.** Under `Inputs`, for small `h`, a Borel set
`A ⊂ U`, plaque-saturated for `F_h` and Lebesgue-null, meets the discs `𝒟′` in a `dA`-null set.
(Lemma 10.2, which deduces `μ_h(A) = 0` from this, is proved in
`LorenzMap/Statistics.lean`.)

Not formalised: it is Fubini in the boxes `B_j`, which are `C¹` product charts of the stable
foliation of `F_h`; Mathlib has no foliations. -/
def StepSaturatedNull (φ : ℝ → E3 → E3) (Λ : Set E3) (μ : ProbabilityMeasure E3) (V : E3 → ℝ)
    (c₀ : ℝ) (sd : SecData) (c : ℝ) (cd : ChainData) : Prop :=
  Inputs φ Λ μ V c₀ sd → ∃ h₀ > 0, ∀ h, 0 < h → h < h₀ →
    ∀ A : Set E3, MeasurableSet A → cd.Saturated h {x | V x ≤ c} A → volume A = 0 →
      cd.area {st | cd.emb st ∈ A} = 0

/-- **Hypothesis: Corollary 8.1**, under `Inputs` and the conclusion of Proposition 5.1 (`W n < 1` for some `n`; `W n` stands for `W_n(s; φ^T)`). There are `C` and `h₀ > 0` such
that for `0 ≤ h < h₀` and `u ∈ L¹(𝒟′)`, the averages `(1/m) Σ_{k<m} 𝓛_h^k u` converge in `L¹` to
some `Π_h u` with `𝓛_h Π_h u = Π_h u` a.e., `‖Π_h u‖²_{H^s} ≤ (C ‖u‖_{L¹})²`, `∫ Π_h u dA = ∫ u dA`,
and `Π_h u ≥ 0` a.e. when `u ≥ 0` a.e. (`𝓛_0` is the operator of `F₀ = φ^T`.)

Not formalised: it rests on Proposition 7.1, a Lasota–Yorke inequality in the fractional
Sobolev space `H^s` (Gagliardo seminorm, Fourier characterisation, the compact embedding of `H^s`
in `L¹` on bounded domains), on Lemma 6.1 and on the mean ergodic theorem for `𝓛_h`. None of
the `H^s` theory is in Mathlib, and Proposition 7.1 also needs the `C^{1+α}` foliation of
`F_h` (Proposition 4.5). -/
def StepCesaro (φ : ℝ → E3 → E3) (Λ : Set E3) (μ : ProbabilityMeasure E3) (V : E3 → ℝ)
    (c₀ : ℝ) (sd : SecData) (T s : ℝ) (W : ℕ → ℝ) (cd : ChainData) : Prop :=
  Inputs φ Λ μ V c₀ sd → (∃ n, W n < 1) → ∃ C : ℝ, ∃ h₀ > 0, ∀ h, 0 ≤ h → h < h₀ →
    ∀ u : cd.St → ℝ, Integrable u cd.area →
      ∃ Pu : cd.St → ℝ, Integrable Pu cd.area ∧
        Tendsto (fun m : ℕ => ∫⁻ st, ‖(m : ℝ)⁻¹ *
            ∑ k ∈ Finset.range m, (cd.transfer (Fh φ T h) h)^[k] u st - Pu st‖ₑ ∂cd.area)
          atTop (𝓝 0) ∧
        cd.transfer (Fh φ T h) h Pu =ᵐ[cd.area] Pu ∧
        cd.HsNormSq s Pu ≤ ENNReal.ofReal ((C * ∫ st, |u st| ∂cd.area) ^ 2) ∧
        ∫ st, Pu st ∂cd.area = ∫ st, u st ∂cd.area ∧
        (0 ≤ᵐ[cd.area] u → 0 ≤ᵐ[cd.area] Pu)

/-- **Hypothesis: Proposition 9.3, the zero–one law**, under `Inputs` and the conclusion
of Proposition 5.1 (`W n < 1` for some `n`). There is `h₀ > 0` such that for `0 < h < h₀`,
every Borel `A ⊂ U` with `x ∈ A ⟺ F_h x ∈ A` for `x ∈ U`, plaque-saturated for `F_h`, has Lebesgue
measure `0` or `Leb(U)`.

Not formalised: its proof uses Corollary 8.1 along `h_k → 0` (compactness of `H^s` in `L¹`),
Lemma 9.1 (uniqueness of the invariant density of `𝓛_{F₀}`: shadowing, Proposition 4.7(b), ergodicity of `φ^T`, plaque saturation of the non-generic set, coupling of chains over
one orbit) and the convergence `𝓛_{h_k} u → 𝓛_{F₀} u` (`C¹` convergence of the foliations); see
`StepCesaro` and `StepChain` for what is missing from Mathlib. -/
def StepZeroOne (φ : ℝ → E3 → E3) (Λ : Set E3) (μ : ProbabilityMeasure E3) (V : E3 → ℝ)
    (c₀ : ℝ) (sd : SecData) (c T : ℝ) (W : ℕ → ℝ) (cd : ChainData) : Prop :=
  Inputs φ Λ μ V c₀ sd → (∃ n, W n < 1) → ∃ h₀ > 0, ∀ h, 0 < h → h < h₀ →
    ∀ A : Set E3, MeasurableSet A → cd.Saturated h {x | V x ≤ c} A →
      (∀ x ∈ {x | V x ≤ c}, x ∈ A ↔ Fh φ T h x ∈ A) →
      volume A = 0 ∨ volume A = volume {x | V x ≤ c}

/-- **Birkhoff's pointwise ergodic theorem**, for a measurable map of `ℝ³`, an invariant
probability measure and a bounded continuous observable: the averages converge a.e.

A standard theorem (Birkhoff 1931), not in Mathlib, which has the von Neumann mean ergodic theorem
only. -/
def BirkhoffPointwise : Prop :=
  ∀ (F : E3 → E3) (ν : ProbabilityMeasure E3), Measurable F → IsInvariant F ν →
    ∀ g : E3 →ᵇ ℝ, ∀ᵐ x ∂(ν : Measure E3),
      ∃ L, Tendsto (fun n => birkhoffAverage ℝ F g n x) atTop (𝓝 L)

end LorenzMap
