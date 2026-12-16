/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LorenzMap.LeafSpace
import LorenzMap.ReturnMap
import LorenzMap.FlowApprox
import LorenzMap.Statistics

/-!
# The final theorem: Theorem A from the stated hypotheses

`TheoremA` is the conclusion of Theorem A for the classical Runge–Kutta map of the Lorenz
field at `(10, 28, 8/3)`. `theoremA_of_hypotheses` derives it from explicit hypotheses
(Section 3): the published theorems and standard results (`SingularHyperbolic`,
`PhysicalMeasure`, `SRBUniqueness`, `FlowAndLyapunov`, `TuckerSection`, `BirkhoffPointwise`); the
outcomes of the certified computations (`Itinerary`, `StatementD`, `A1`–`A4`, with the centre
curve); and the steps of the proof that are not formalised (`StepLeafSpace`, `StepPointForm`,
`StepExpansion`, `StepTransversality`, `StepChain`, `StepSaturatedNull`, `StepCesaro`,
`StepZeroOne`, `StepConvergence`), each an implication from the published theorems and the
computations. None of the hypotheses is proved in this development.
-/

open MeasureTheory Filter Topology Set Metric

noncomputable section

namespace LorenzMap

/-- **The conclusion of Theorem A.** There are a compact neighbourhood `U` of the attractor
`Λ`, inside its topological basin, and `h₀ > 0` such that for every `0 < h < h₀`:
`Φ_h(U) ⊂ int U`; `Φ_h` has an invariant probability `μ_h` whose basin contains Lebesgue-a.e. point
of `U`, `μ_h` is a physical measure of `Φ_h`, and it is the only physical measure of `Φ_h` whose
basin meets `U` in positive measure; and `μ_h → μ` weak-* as `h → 0⁺`. -/
def TheoremA (φ : ℝ → E3 → E3) (Λ : Set E3) (μ : ProbabilityMeasure E3) : Prop :=
  ∃ U : Set E3, IsCompact U ∧ Λ ⊆ interior U ∧ U ⊆ topBasin φ Λ ∧
    ∃ h₀ > 0, ∃ μh : ℝ → ProbabilityMeasure E3,
      (∀ h, 0 < h → h < h₀ →
        rk4 h '' U ⊆ interior U ∧
        IsInvariant (rk4 h) (μh h) ∧
        (∀ᵐ x ∂(volume.restrict U), x ∈ basin (rk4 h) (μh h)) ∧
        IsPhysical (rk4 h) (μh h) ∧
        (∀ ν : ProbabilityMeasure E3, IsPhysical (rk4 h) ν →
          0 < volume (basin (rk4 h) ν ∩ U) → ν = μh h)) ∧
      Tendsto μh (𝓝[>] 0) (𝓝 μ)

/-- Null sets pulled back by the iterates of a map that pulls null sets back to null sets on `U`
and maps `U` into itself. -/
lemma iterate_null_preimage {Φ : E3 → E3} {U : Set E3} (hmaps : MapsTo Φ U U)
    (hnull : ∀ Z : Set E3, volume Z = 0 → volume (U ∩ Φ ⁻¹' Z) = 0) :
    ∀ (j : ℕ) (Z : Set E3), volume Z = 0 → volume (U ∩ Φ^[j] ⁻¹' Z) = 0 := by
  intro j
  induction j with
  | zero => intro Z hZ; exact measure_mono_null inter_subset_right hZ
  | succ j ih =>
    intro Z hZ
    refine measure_mono_null ?_ (hnull _ (ih Z hZ))
    intro x ⟨hxU, hxZ⟩
    refine ⟨hxU, hmaps hxU, ?_⟩
    simpa [Function.iterate_succ_apply] using hxZ

/-- **Theorem A from the stated hypotheses.** The published theorems and standard results
(`SingularHyperbolic`, `PhysicalMeasure`, `SRBUniqueness`, `FlowAndLyapunov`, `TuckerSection`,
`BirkhoffPointwise`), the certified computations (`Itinerary`, `StatementD`, `A1`–`A4`) and the
steps that are not formalised (`StepLeafSpace`: Proposition 14.7; `StepPointForm`:
Proposition 12.3; `StepExpansion`: Lemma 15.4; `StepTransversality`: the
analytic part of the proofs of Proposition 5.1 and Proposition 4.15; `StepChain`: the chain on discs;
`StepSaturatedNull`: Lemma 4.12; `StepCesaro`: Corollary 8.1; `StepZeroOne`:
Proposition 9.3; `StepConvergence`: the limit step of Lemma 10.5) imply the conclusion
of Theorem A for the classical Runge–Kutta map of the Lorenz field at `(10, 28, 8/3)`.

Proved here, from these hypotheses: the contradiction of Section 16 with Proposition 15.6 and Proposition 15.11, which gives Proposition 5.1; continuity of the return map
(Lemma 12.1(c)); `Φ_h(U) ⊂ int U` (Proposition 4.2(c), first assertion); Lemma 10.1 to Lemma 10.3 for `F_h`; the passage from `F_h` to `Φ_h` (Lemma 10.4); and in
Lemma 10.5 the support of `μ_h` in `U`, compactness, flow invariance of cluster points
(the `C⁰` part of Proposition 4.3) and their identification with `μ`.

This is an implication from the listed hypotheses and nothing more. -/
theorem theoremA_of_hypotheses (φ : ℝ → E3 → E3) (Λ : Set E3) (μ : ProbabilityMeasure E3)
    (V : E3 → ℝ) (c₀ c T s : ℝ) (sd : SecData) (ld : LeafData) (W : ℕ → ℝ) (cd : ChainData)
    (hSH : SingularHyperbolic φ Λ) (hPM : PhysicalMeasure φ Λ μ) (hSRB : SRBUniqueness φ Λ μ) (hFL : FlowAndLyapunov φ Λ V c₀) (hTS : TuckerSection φ Λ sd)
    (hIt : Itinerary φ sd) (hStD : StatementD φ sd)
    (hA1 : A1 sd) (hA2 : A2 φ sd) (hA3 : A3 φ sd) (hA4 : A4 φ sd)
    (hc : 0 < c) (hcc : c ≤ c₀) (hT : 0 < T)
    (hLS : StepLeafSpace φ Λ μ V c₀ sd ld)
    (hPtF : StepPointForm φ Λ μ V c₀ sd) (hExpn : StepExpansion φ Λ μ V c₀ sd ld)
    (hTr : StepTransversality φ Λ μ V c₀ sd ld W)
    (hChain : StepChain φ Λ μ V c₀ sd c T cd) (hSatN : StepSaturatedNull φ Λ μ V c₀ sd c cd)
    (hCes : StepCesaro φ Λ μ V c₀ sd T s W cd) (hZero : StepZeroOne φ Λ μ V c₀ sd c T W cd)
    (hBirk : BirkhoffPointwise)
    (hConv : StepConvergence φ Λ μ V c₀ sd c) :
    TheoremA φ Λ μ := by
  have hInp : Inputs φ Λ μ V c₀ sd :=
    ⟨hSH, hPM, hSRB, hFL, hTS, hIt, hStD, hA1, hA2, hA3, hA4⟩
  set U := {x | V x ≤ c} with hUdef
  have hVc : Continuous V := hFL.V_smooth.continuous
  have hUc : IsCompact U := hFL.V_compact.of_isClosed_subset (isClosed_le hVc continuous_const)
    (fun x hx => le_trans hx hcc)
  have hUm : MeasurableSet U := (isClosed_le hVc continuous_const).measurableSet
  have hopen : IsOpen {x | V x < c} := isOpen_lt hVc continuous_const
  have hint : {x | V x < c} ⊆ interior U :=
    interior_maximal (fun x (hx : V x < c) => (le_of_lt hx : V x ≤ c)) hopen
  have hΛU : Λ ⊆ interior U := fun x hx => hint (by
    show V x < c; rw [(hFL.V_zero x).2 hx]; exact hc)
  have hUpos : 0 < volume U := by
    have h0 : (0 : E3) ∈ {x | V x < c} := by
      show V 0 < c; rw [(hFL.V_zero 0).2 hSH.zero_mem]; exact hc
    exact lt_of_lt_of_le (hopen.measure_pos volume ⟨0, h0⟩)
      (measure_mono fun x (hx : V x < c) => (le_of_lt hx : V x ≤ c))
  -- Proposition 4.2(c), first assertion
  obtain ⟨h₀₁, hh₀₁, htrap⟩ := rk4_sublevel hc hFL.V_smooth hUc (fun x h1 h2 =>
    hFL.V_decrease x (le_trans h2 hcc) (fun hx => by
      have := (hFL.V_zero x).2 hx; linarith [half_pos hc]))
  -- Proposition 5.1, by the contradiction of Section 16
  obtain ⟨n, hn⟩ := transversality hInp hLS (returnMap_continuousWithinAt hFL hTS hIt) hPtF hExpn hTr
  -- Lemma 10.3 for `F_h`
  obtain ⟨h₁, hh₁, hstat⟩ :=
    exists_ae_basin_Fh φ Λ μ V c₀ c T s sd W cd hc hcc hChain hSatN hCes hZero hBirk hInp ⟨n, hn⟩
  -- `Φ_h` is nonsingular on `U`
  obtain ⟨h₂, hh₂, hnull⟩ := rk4_null_preimage hUc
  set h₀ := min (min h₀₁ h₁) (min h₂ T) with hh₀def
  have hh₀ : 0 < h₀ := lt_min (lt_min hh₀₁ hh₁) (lt_min hh₂ hT)
  set μh : ℝ → ProbabilityMeasure E3 := fun h =>
    if hh : 0 < h ∧ h < h₁ then Classical.choose (hstat h hh.1 hh.2)
    else ⟨Measure.dirac 0, inferInstance⟩ with hμh
  have hsmall : ∀ h, 0 < h → h < h₀ →
      h < h₀₁ ∧ h < h₁ ∧ h < h₂ ∧ h < T := by
    intro h _ hh
    have h1 := lt_of_lt_of_le hh (min_le_left _ _)
    have h2 := lt_of_lt_of_le hh (min_le_right _ _)
    exact ⟨lt_of_lt_of_le h1 (min_le_left _ _), lt_of_lt_of_le h1 (min_le_right _ _),
      lt_of_lt_of_le h2 (min_le_left _ _), lt_of_lt_of_le h2 (min_le_right _ _)⟩
  have hmaps : ∀ h, 0 < h → h < h₀ → MapsTo (rk4 h) U U := fun h hh0 hh x hx =>
    le_of_lt (htrap h hh0 (hsmall h hh0 hh).1 x hx)
  -- a.e. point of `U` is `Φ_h`-generic for `μ_h`
  have hgen : ∀ h, 0 < h → h < h₀ → ∀ᵐ x ∂(volume.restrict U), x ∈ basin (rk4 h) (μh h) := by
    intro h hh0 hh
    obtain ⟨_, hh1, hh2, hhT⟩ := hsmall h hh0 hh
    have hμ : μh h = Classical.choose (hstat h hh0 hh1) := by
      simp only [hμh, dif_pos (And.intro hh0 hh1)]
    have hF := Classical.choose_spec (hstat h hh0 hh1)
    rw [← hμ] at hF
    set N := ⌊T / h⌋₊
    have hN : 0 < N := by
      apply Nat.floor_pos.2
      rw [one_le_div hh0]; exact hhT.le
    rw [ae_restrict_iff' hUm] at hF ⊢
    have hbad : volume (U ∩ {y | y ∉ basin ((rk4 h)^[N]) (μh h)}) = 0 := by
      rw [ae_iff] at hF
      refine measure_mono_null ?_ hF
      intro y ⟨hyU, hy⟩ hy'
      exact hy (hy' hyU)
    have hj : ∀ j, ∀ᵐ x ∂volume, x ∈ U → j < N → (rk4 h)^[j] x ∈ basin ((rk4 h)^[N]) (μh h) := by
      intro j
      have h0 := iterate_null_preimage (hmaps h hh0 hh) (hnull h hh0 hh2) j _ hbad
      rw [ae_iff]
      refine measure_mono_null ?_ h0
      intro x hx
      simp only [mem_setOf_eq, Classical.not_imp] at hx
      obtain ⟨hxU, _, hxB⟩ := hx
      exact ⟨hxU, Set.MapsTo.iterate (hmaps h hh0 hh) j hxU, hxB⟩
    filter_upwards [ae_all_iff.2 hj] with x hx hxU
    exact basin_of_blocks hN fun j hjN => hx j hxU hjN
  refine ⟨U, hUc, hΛU, fun x hx => hFL.V_basin (le_trans hx hcc), h₀, hh₀, μh, ?_, ?_⟩
  · intro h hh0 hh
    have hg := hgen h hh0 hh
    -- a generic point exists
    have hne : (ae (volume.restrict U)).NeBot := ae_restrict_neBot.2 hUpos.ne'
    obtain ⟨x, hx⟩ := hg.exists
    have hinv := isInvariant_of_mem_basin (continuous_rk4 h) hx
    have hphys : IsPhysical (rk4 h) (μh h) := by
      refine ⟨hinv, pos_iff_ne_zero.2 fun h0 => hUpos.ne' ?_⟩
      have h1 : volume.restrict U (basin (rk4 h) (μh h))ᶜ = 0 := by
        exact ae_iff.1 hg
      have h2 : volume.restrict U (basin (rk4 h) (μh h)) = 0 :=
        nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans h0.le)
      have := measure_union_null h2 h1
      rw [union_compl_self, Measure.restrict_apply_univ] at this
      exact this
    refine ⟨?_, hinv, hg, hphys, fun ν _ hν => eq_of_basin_ae hUm hg hν⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hint (htrap h hh0 (hsmall h hh0 hh).1 x hx)
  · -- convergence: `μ_h` is carried by `U`; every cluster point is `μ`
    have hmemU : ∀ᶠ h in 𝓝[>] (0 : ℝ), (μh h : Measure E3) U = 1 := by
      filter_upwards [Ioo_mem_nhdsGT hh₀] with h hh
      have hne : (ae (volume.restrict U)).NeBot := ae_restrict_neBot.2 hUpos.ne'
      obtain ⟨x, hxU, hx⟩ := ((ae_restrict_mem hUm).and (hgen h hh.1 hh.2)).exists
      exact measure_eq_one_of_basin (isClosed_le hVc continuous_const) (hmaps h hh.1 hh.2) hxU hx
    refine tendsto_of_clusterPts hUc hmemU fun μ' hμ' => ?_
    have hgen' := hConv hInp μh ⟨h₀, hh₀, hgen⟩ μ' hμ'
    have hφt : ∀ t ≥ (0 : ℝ), Continuous (φ t) := fun t ht => (hFL.flow_diff t ht).continuous
    have hcar : ∀ᶠ h in 𝓝[>] (0 : ℝ), (μh h : Measure E3) U = 1 ∧ IsInvariant (rk4 h) (μh h) ∧
        MapsTo (rk4 h) U U := by
      filter_upwards [hmemU, Ioo_mem_nhdsGT hh₀] with h hU1 hh
      refine ⟨hU1, ?_, hmaps h hh.1 hh.2⟩
      have hne : (ae (volume.restrict U)).NeBot := ae_restrict_neBot.2 hUpos.ne'
      obtain ⟨x, hx⟩ := (hgen h hh.1 hh.2).exists
      exact isInvariant_of_mem_basin (continuous_rk4 h) hx
    have hinv := isInvariant_of_clusterPt hφt hUc hcar
      (fun t ht ε hε => rk4_iterate_tendsto_flow hFL.flow_ode hFL.flow_cont hFL.flow_zero
        hFL.flow_add hUc hh₀ hmaps ht hε) hμ'
    exact eq_of_invariant_generic hφt hFL.flow_cont hinv hgen'

end LorenzMap
