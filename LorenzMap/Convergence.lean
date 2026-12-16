/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LorenzMap.Physical

/-!
# Convergence of `μ_h`: the measure-theoretic steps

The parts of the proof of Lemma 10.5 that are ordinary measure theory. Proved in full:
* `measure_eq_one_of_basin`: a measure with a generic point whose orbit stays in a closed `U`
  gives `U` full mass;
* `tendsto_of_clusterPts`: a family of probability measures carried by a compact `U` converges
  to `μ` if every cluster point is `μ` (Prokhorov);
* `eq_of_invariant_generic`: a flow-invariant probability `μ'` for which `μ'`-a.e. point is
  generic for `μ` under the flow is `μ` (Fubini and dominated convergence).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace LorenzMap

lemma measure_eq_one_of_basin {Φ : E3 → E3} {U : Set E3} (hUc : IsClosed U)
    (hmaps : MapsTo Φ U U) {ν : ProbabilityMeasure E3} {x : E3} (hxU : x ∈ U)
    (hx : x ∈ basin Φ ν) : (ν : Measure E3) U = 1 := by
  have hemp : ∀ n, (empirical Φ x n : Measure E3) U = 1 := by
    intro n
    change empiricalMeasure Φ x n U = 1
    simp only [empiricalMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
      smul_eq_mul]
    rw [Finset.sum_congr rfl fun k _ => Measure.dirac_apply_of_mem (hmaps.iterate k hxU)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    rw [ENNReal.inv_mul_cancel] <;> simp
  have := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hx hUc
  simp only [hemp, limsup_const] at this
  exact le_antisymm prob_le_one this

/-- Prokhorov: a family carried by a compact set, with `μ` as its only cluster point, tends to `μ`. -/
lemma tendsto_of_clusterPts {U : Set E3} (hU : IsCompact U) {l : Filter ℝ}
    {ν : ℝ → ProbabilityMeasure E3} {μ : ProbabilityMeasure E3}
    (hmem : ∀ᶠ h in l, (ν h : Measure E3) U = 1)
    (hclu : ∀ μ' : ProbabilityMeasure E3, MapClusterPt μ' l ν → μ' = μ) :
    Tendsto ν l (𝓝 μ) := by
  set S := {P : ProbabilityMeasure E3 | (P : Measure E3) U = 1}
  have htight : IsTightMeasureSet {((P : ProbabilityMeasure E3) : Measure E3) | P ∈ S} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨U, hU, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    rw [measure_compl hU.isClosed.measurableSet (measure_ne_top _ _), measure_univ]
    simp only [mem_setOf_eq, S] at hP
    rw [hP, tsub_self]
    exact zero_le
  exact (isCompact_closure_of_isTightMeasureSet htight).tendsto_nhds_of_unique_mapClusterPt
    (hmem.mono fun h hh => subset_closure hh) fun μ' _ h => hclu μ' h

/-- A flow-invariant probability `μ'` whose a.e. point is generic for `μ` under the flow is `μ`. -/
lemma eq_of_invariant_generic {φ : ℝ → E3 → E3} (hφt : ∀ t ≥ (0 : ℝ), Continuous (φ t))
    (hcont : ContinuousOn (fun q : ℝ × E3 => φ q.1 q.2) (Ici 0 ×ˢ univ))
    {μ' μ : ProbabilityMeasure E3} (hinv : ∀ t ≥ (0 : ℝ), IsInvariant (φ t) μ')
    (hgen : (μ' : Measure E3) (flowBasin φ μ)ᶜ = 0) : μ' = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  set F : E3 → ℝ → ℝ := fun x t => g (φ (max t 0) x) with hFdef
  have hF : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun q : E3 × ℝ => (max q.2 0, q.1) := by fun_prop
    exact g.continuous.comp (hcont.comp_continuous h1 fun q => ⟨show (0:ℝ) ≤ max q.2 0 from le_max_right _ _, trivial⟩)
  have havg : ∀ T > (0 : ℝ), ∀ x, flowAvg φ g x T = T⁻¹ * ∫ t in (0 : ℝ)..T, F x t := by
    intro T hT x
    unfold flowAvg
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT.le] at ht
    simp only [hFdef, max_eq_left ht.1]
  have hbound : ∀ x t, ‖F x t‖ ≤ ‖g‖ := fun x t => g.norm_coe_le_norm _
  -- the mean of the time averages is the mean of `g`
  have hmean : ∀ T > (0 : ℝ), ∫ x, flowAvg φ g x T ∂(μ' : Measure E3) =
      ∫ x, g x ∂(μ' : Measure E3) := by
    intro T hT
    simp_rw [havg T hT]
    rw [integral_const_mul]
    simp_rw [intervalIntegral.integral_of_le hT.le]
    haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
      isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    have hint : Integrable (Function.uncurry F)
        ((μ' : Measure E3).prod (volume.restrict (Ioc (0 : ℝ) T))) :=
      Integrable.of_bound hF.aestronglyMeasurable ‖g‖
        (Eventually.of_forall fun q => hbound q.1 q.2)
    rw [integral_integral_swap hint]
    have hinner : ∀ t ∈ Ioc (0 : ℝ) T, ∫ x, F x t ∂(μ' : Measure E3) =
        ∫ x, g x ∂(μ' : Measure E3) := by
      intro t ht
      simp only [hFdef, max_eq_left ht.1.le]
      have := hinv t ht.1.le
      unfold IsInvariant at this
      rw [← integral_map (hφt t ht.1.le).aemeasurable g.continuous.aestronglyMeasurable, this]
    rw [setIntegral_congr_fun measurableSet_Ioc hinner, setIntegral_const]
    simp only [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT.le,
      smul_eq_mul]
    field_simp
  -- dominated convergence
  have hlim : Tendsto (fun T => ∫ x, flowAvg φ g x T ∂(μ' : Measure E3)) atTop
      (𝓝 (∫ _x, (∫ y, g y ∂(μ : Measure E3)) ∂(μ' : Measure E3))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [eventually_gt_atTop 0] with T hT
      have : (fun x => flowAvg φ g x T) = fun x => T⁻¹ * ∫ t in (0 : ℝ)..T, F x t :=
        funext (havg T hT)
      rw [this]
      exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hF 0 T).const_smul T⁻¹).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with T hT
      refine Eventually.of_forall fun x => ?_
      rw [havg T hT x, norm_mul, norm_inv, Real.norm_eq_abs, abs_of_pos hT]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
        (f := F x) (C := ‖g‖) fun t _ => hbound x t
      rw [sub_zero, abs_of_pos hT] at this
      calc T⁻¹ * ‖∫ t in (0 : ℝ)..T, F x t‖ ≤ T⁻¹ * (‖g‖ * T) := by gcongr
        _ = ‖g‖ := by field_simp
    · rw [measure_eq_zero_iff_ae_notMem] at hgen
      filter_upwards [hgen] with x hx
      simp only [mem_compl_iff, not_not] at hx
      exact hx g
  have hconst : Tendsto (fun T => ∫ x, flowAvg φ g x T ∂(μ' : Measure E3)) atTop
      (𝓝 (∫ x, g x ∂(μ' : Measure E3))) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0] with T hT
      exact (hmean T hT).symm)
  have := tendsto_nhds_unique hconst hlim
  rw [this, integral_const]
  simp

end LorenzMap
