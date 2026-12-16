/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LorenzMap.Trapping

/-!
# Basins and physical measures

The measure-theoretic part of Lemma 10.4 (from `F_h` to `Φ_h`). Proved in full:
* `mem_basin_iff`: the basin in terms of Birkhoff averages of bounded continuous functions;
* `basin_of_blocks`: a point all of whose first `N` iterates are generic for `Φ^N` is generic for `Φ`;
* `isInvariant_of_mem_basin`: a measure with a generic point is invariant (for continuous `Φ`);
* `eq_of_basin_ae`: if a.e. point of `U` is generic for `μ_h`, then `μ_h` is the only measure
  whose basin meets `U` in positive measure;
* `rk4_null_preimage`: for small `h`, `Φ_h` pulls Lebesgue-null sets back to null sets on a
  compact set (it is a local diffeomorphism there; Section 10, nonsingularity).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace LorenzMap

lemma integral_empirical (G : E3 → E3) (x : E3) (n : ℕ) (g : E3 →ᵇ ℝ) :
    ∫ y, g y ∂(empirical G x n : Measure E3) = birkhoffAverage ℝ G g (n + 1) x := by
  change ∫ y, g y ∂(empiricalMeasure G x n) = _
  rw [empiricalMeasure, integral_smul_measure, integral_finsetSum_measure]
  · simp only [integral_dirac, birkhoffAverage, birkhoffSum, smul_eq_mul]
    congr 1
    rw [ENNReal.toReal_inv]
    norm_cast
  · intro k _
    exact (integrable_dirac (by simp))

lemma mem_basin_iff {G : E3 → E3} {ν : ProbabilityMeasure E3} {x : E3} :
    x ∈ basin G ν ↔ ∀ g : E3 →ᵇ ℝ,
      Tendsto (fun n => birkhoffAverage ℝ G g n x) atTop (𝓝 (∫ y, g y ∂(ν : Measure E3))) := by
  simp only [basin, mem_setOf_eq, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto,
    integral_empirical]
  exact forall_congr' fun g => tendsto_add_atTop_iff_nat
    (f := fun n => birkhoffAverage ℝ G g n x) 1

lemma sum_range_mul_blocks (a : ℕ → ℝ) (N m : ℕ) :
    ∑ k ∈ Finset.range (m * N), a k = ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range m, a (i * N + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [add_mul, one_mul, Finset.sum_range_add, ih]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]

/-- Averages along `N` interleaved subsequences converge to `I`, so the full averages do. -/
lemma tendsto_avg_of_blocks {a : ℕ → ℝ} {B I : ℝ} {N : ℕ} (hN : 0 < N) (hB : ∀ k, |a k| ≤ B)
    (h : ∀ j < N, Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, a (i * N + j))
      atTop (𝓝 I)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, a k) atTop (𝓝 I) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set f : ℕ → ℝ := fun m => ((m * N : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (m * N), a k with hf
  have hfI : Tendsto f atTop (𝓝 I) := by
    have hf' : f = fun m : ℕ => (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
        (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, a (i * N + j) := by
      funext m
      simp only [hf, sum_range_mul_blocks, ← Finset.mul_sum]
      push_cast
      rw [mul_inv, mul_comm ((m : ℝ)⁻¹)]
      ring
    rw [hf']
    have : Tendsto (fun m : ℕ => (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
        (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, a (i * N + j)) atTop
        (𝓝 ((N : ℝ)⁻¹ * ∑ _j ∈ Finset.range N, I)) :=
      (tendsto_finsetSum _ fun j hj => h j (Finset.mem_range.1 hj)).const_mul _
    have hNI : (N : ℝ)⁻¹ * ∑ _j ∈ Finset.range N, I = I := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by exact_mod_cast hN.ne'), one_mul]
    rwa [hNI] at this
  have hcomp : Tendsto (fun n : ℕ => f (n / N)) atTop (𝓝 I) :=
    hfI.comp (Nat.tendsto_div_const_atTop hN.ne')
  -- the difference is `O(1/n)`
  have hdiff : ∀ n : ℕ, 1 ≤ n → |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, a k - f (n / N)| ≤
      2 * N * B / n := by
    intro n hn
    set m := n / N
    have hmN : m * N ≤ n := Nat.div_mul_le_self n N
    have hnm : n < m * N + N := by
      have := Nat.lt_div_mul_add (a := n) hN; simpa [m] using this
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hsplit : ∑ k ∈ Finset.range n, a k = ∑ k ∈ Finset.range (m * N), a k +
        ∑ k ∈ Finset.range (n - m * N), a (m * N + k) := by
      rw [← Finset.sum_range_add, Nat.add_sub_cancel' hmN]
    have hR : |∑ k ∈ Finset.range (n - m * N), a (m * N + k)| ≤ N * B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ => hB _).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      gcongr
      have : n - m * N ≤ N := by omega
      exact_mod_cast this
    have hS' : |∑ k ∈ Finset.range (m * N), a k| ≤ (m * N : ℕ) * B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ => hB _).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · have hfm : f m = 0 := by simp [hf, hm0]
      rw [hfm, sub_zero, hsplit, hm0, zero_mul, Finset.sum_range_zero, zero_add, abs_mul,
        abs_inv, abs_of_pos hn0, inv_mul_le_iff₀ hn0]
      calc _ ≤ (N : ℝ) * B := by simpa [hm0] using hR
        _ ≤ n * (2 * N * B / n) := by
          rw [mul_div_cancel₀ _ hn0.ne']; nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    · have hmN0 : (0 : ℝ) < ((m * N : ℕ) : ℝ) := by
        have : 0 < m * N := Nat.mul_pos hm0 hN
        exact_mod_cast this
      have hle : ((m * N : ℕ) : ℝ) ≤ n := by exact_mod_cast hmN
      have hge : (n : ℝ) - N ≤ ((m * N : ℕ) : ℝ) := by
        have : n ≤ m * N + N := hnm.le
        have : (n : ℝ) ≤ ((m * N : ℕ) : ℝ) + N := by exact_mod_cast this
        linarith
      set S' := ∑ k ∈ Finset.range (m * N), a k
      set R := ∑ k ∈ Finset.range (n - m * N), a (m * N + k)
      have heq : (n : ℝ)⁻¹ * (S' + R) - ((m * N : ℕ) : ℝ)⁻¹ * S' =
          R / n + S' * (((m * N : ℕ) : ℝ) - n) / (n * ((m * N : ℕ) : ℝ)) := by
        field_simp
        ring
      simp only [hf]
      rw [hsplit, heq]
      have h1 : |R / n| ≤ N * B / n := by
        rw [abs_div, abs_of_pos hn0]; exact div_le_div_of_nonneg_right hR hn0.le
      have h2 : |S' * (((m * N : ℕ) : ℝ) - n) / (n * ((m * N : ℕ) : ℝ))| ≤ N * B / n := by
        rw [abs_div, abs_mul, abs_of_pos (mul_pos hn0 hmN0), abs_of_nonpos (a := ((m * N : ℕ) : ℝ) - n) (by linarith)]
        rw [div_le_div_iff₀ (mul_pos hn0 hmN0) hn0]
        have hNn : (n : ℝ) - ((m * N : ℕ) : ℝ) ≤ N := by linarith
        calc |S'| * -(((m * N : ℕ) : ℝ) - n) * n ≤ (((m * N : ℕ) : ℝ) * B) * N * n := by
              gcongr
              · nlinarith [abs_nonneg S']
              · linarith
          _ = N * B * (n * ((m * N : ℕ) : ℝ)) := by ring
      calc _ ≤ |R / n| + |S' * (((m * N : ℕ) : ℝ) - n) / (n * ((m * N : ℕ) : ℝ))| :=
            abs_add_le _ _
        _ ≤ N * B / n + N * B / n := add_le_add h1 h2
        _ = 2 * N * B / n := by ring
  have hzero : Tendsto (fun n : ℕ => 2 * N * B / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hsub : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, a k - f (n / N))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs]
    exact hdiff n hn
  have := hsub.add hcomp
  simp only [sub_add_cancel, zero_add] at this
  exact this

/-- If `Φ^j x` is generic for `Φ^N` and `ν` for every `j < N`, then `x` is generic for `Φ` and `ν`
(the step of the proof of Lemma 10.4: if all `Φ_h^j x`, `0 ≤ j < N`, are `F_h`-generic,
the `Φ_h`-averages of `x` converge to `μ_h`). -/
lemma basin_of_blocks {Φ : E3 → E3} {N : ℕ} (hN : 0 < N) {ν : ProbabilityMeasure E3} {x : E3}
    (h : ∀ j < N, Φ^[j] x ∈ basin (Φ^[N]) ν) : x ∈ basin Φ ν := by
  rw [mem_basin_iff]
  intro g
  have hblk : ∀ j < N, Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m,
      g (Φ^[i * N + j] x)) atTop (𝓝 (∫ y, g y ∂(ν : Measure E3))) := by
    intro j hj
    have := (mem_basin_iff.1 (h j hj)) g
    refine this.congr fun m => ?_
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Function.iterate_mul, ← Function.iterate_add_apply, mul_comm]
  have := tendsto_avg_of_blocks (a := fun k => g (Φ^[k] x)) (B := ‖g‖) hN
    (fun k => by rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm _) hblk
  refine this.congr fun n => ?_
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]

/-- A probability measure with a generic point is invariant under a continuous map. -/
lemma isInvariant_of_mem_basin {Φ : E3 → E3} (hΦ : Continuous Φ) {ν : ProbabilityMeasure E3}
    {x : E3} (hx : x ∈ basin Φ ν) : IsInvariant Φ ν := by
  unfold IsInvariant
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map hΦ.aemeasurable g.continuous.aestronglyMeasurable]
  set gΦ : E3 →ᵇ ℝ := g.compContinuous ⟨Φ, hΦ⟩
  have h1 := (mem_basin_iff.1 hx) gΦ
  have h2 := (mem_basin_iff.1 hx) g
  have hdiff : Tendsto (fun n => birkhoffAverage ℝ Φ gΦ n x - birkhoffAverage ℝ Φ g n x)
      atTop (𝓝 0) := by
    have heq : ∀ n, birkhoffAverage ℝ Φ gΦ n x - birkhoffAverage ℝ Φ g n x =
        (n : ℝ)⁻¹ * (g (Φ^[n] x) - g x) := by
      intro n
      have : birkhoffAverage ℝ Φ gΦ n x = birkhoffAverage ℝ Φ g n (Φ x) := by
        simp only [birkhoffAverage, birkhoffSum, gΦ, BoundedContinuousFunction.compContinuous_apply,
          ContinuousMap.coe_mk]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Function.iterate_succ_apply' Φ k x, Function.iterate_succ_apply]
      rw [this, birkhoffAverage_apply_sub_birkhoffAverage, smul_eq_mul]
    simp_rw [heq]
    refine squeeze_zero_norm (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat (2 * ‖g‖))
    rw [norm_mul, norm_inv, Real.norm_natCast, div_eq_inv_mul]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    linarith [g.norm_coe_le_norm (Φ^[n] x), g.norm_coe_le_norm x]
  have := tendsto_nhds_unique (h1.sub h2) (by simpa using hdiff)
  have h3 : ∫ y, gΦ y ∂(ν : Measure E3) = ∫ y, g (Φ y) ∂(ν : Measure E3) := rfl
  linarith

/-- If Lebesgue-a.e. point of `U` is generic for `μ'`, then any `ν` whose basin meets `U` in
positive measure is `μ'`. -/
lemma eq_of_basin_ae {Φ : E3 → E3} {U : Set E3} (hUm : MeasurableSet U)
    {μ' ν : ProbabilityMeasure E3} (hae : ∀ᵐ x ∂(volume.restrict U), x ∈ basin Φ μ')
    (hν : 0 < volume (basin Φ ν ∩ U)) : ν = μ' := by
  rw [ae_restrict_iff' hUm, ae_iff] at hae
  have hne : (basin Φ ν ∩ U ∩ basin Φ μ').Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    refine hν.ne' (measure_mono_null ?_ hae)
    intro x ⟨hxν, hxU⟩ hx
    exact (eq_empty_iff_forall_notMem.1 he) x ⟨⟨hxν, hxU⟩, hx hxU⟩
  obtain ⟨x, ⟨hxν, _⟩, hxμ⟩ := hne
  exact tendsto_nhds_unique hxν hxμ

lemma contDiff_rk4Incr_left (h : ℝ) : ContDiff ℝ ⊤ (rk4Incr h) := by
  unfold rk4Incr
  fun_prop

/-- For small `h`, `Φ_h` pulls Lebesgue-null sets back to null sets inside a compact set `U`:
on balls of radius 1 around `U` it is injective with invertible derivative (`Φ_h = id + h Ψ_h`,
`‖DΨ_h‖` bounded), and the change-of-variables formula applies. -/
lemma rk4_null_preimage {U : Set E3} (hU : IsCompact U) :
    ∃ h₀ > 0, ∀ h, 0 < h → h < h₀ → ∀ Z : Set E3, volume Z = 0 →
      volume (U ∩ rk4 h ⁻¹' Z) = 0 := by
  have hD : Continuous fun p : ℝ × E3 => fderiv ℝ (rk4Incr p.1) p.2 := by
    have hu : ContDiff ℝ ⊤ (fun q : (ℝ × E3) × E3 => rk4Incr q.1.1 q.2) := by
      unfold rk4Incr; fun_prop
    exact (ContDiff.fderiv (f := fun (p : ℝ × E3) (y : E3) => rk4Incr p.1 y) (n := 0) hu
      contDiff_snd (by simp)).continuous
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod hU.cthickening).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ cthickening 1 U) hD.continuousOn
  set K' := max K 0 + 1 with hK'
  have hK'0 : 0 < K' := by positivity
  refine ⟨min 1 (1 / (2 * K')), lt_min one_pos (by positivity), ?_⟩
  intro h hh0 hh Z hZ
  have hh1 : h ≤ 1 := (lt_of_lt_of_le hh (min_le_left _ _)).le
  have hhK : h * K' < 1 / 2 := by
    have := lt_of_lt_of_le hh (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have hdiffΨ : ∀ y, DifferentiableAt ℝ (rk4Incr h) y := fun y =>
    ((contDiff_rk4Incr_left h).differentiable (by simp)) y
  have hderiv : ∀ y, HasFDerivAt (rk4 h)
      (ContinuousLinearMap.id ℝ E3 + h • fderiv ℝ (rk4Incr h) y) y := fun y =>
    (hasFDerivAt_id y).add ((hdiffΨ y).hasFDerivAt.const_smul h)
  set Z' := toMeasurable volume Z
  have hball : ∀ x ∈ U, volume (ball x 1 ∩ rk4 h ⁻¹' Z') = 0 := by
    intro x hx
    have hsub : ball x 1 ⊆ cthickening 1 U :=
      (ball_subset_thickening hx 1).trans (thickening_subset_cthickening 1 U)
    have hbound : ∀ y ∈ ball x 1, ‖fderiv ℝ (rk4Incr h) y‖ ≤ K' := fun y hy =>
      (hK (h, y) ⟨⟨hh0.le, hh1⟩, hsub hy⟩).trans (by linarith [le_max_left K 0])
    have hinj : InjOn (rk4 h) (ball x 1) := by
      intro y hy z hz heq
      have hlip := (convex_ball x 1).norm_image_sub_le_of_norm_fderiv_le
        (fun w _ => hdiffΨ w) hbound hy hz
      have hyz : z - y = h • (rk4Incr h y - rk4Incr h z) := by
        unfold rk4 at heq
        rw [smul_sub]
        linear_combination (norm := module) (-1 : ℝ) • heq
      have hn : ‖z - y‖ = h * ‖rk4Incr h z - rk4Incr h y‖ := by
        rw [hyz, norm_smul, Real.norm_eq_abs, abs_of_pos hh0, norm_sub_rev]
      have : ‖z - y‖ ≤ h * K' * ‖z - y‖ := by
        calc ‖z - y‖ = h * ‖rk4Incr h z - rk4Incr h y‖ := hn
          _ ≤ h * (K' * ‖z - y‖) := mul_le_mul_of_nonneg_left hlip hh0.le
          _ = h * K' * ‖z - y‖ := by ring
      have h0 : ‖z - y‖ = 0 := by nlinarith [norm_nonneg (z - y)]
      exact (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm
    have hdet : ∀ y ∈ ball x 1, LinearMap.det
        ((ContinuousLinearMap.id ℝ E3 + h • fderiv ℝ (rk4Incr h) y : E3 →L[ℝ] E3) :
          E3 →ₗ[ℝ] E3) ≠ 0 := by
      intro y hy hdet0
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff] at hdet0
      obtain ⟨v, hv, hv0⟩ := hdet0
      rw [LinearMap.mem_ker] at hv
      have hv' : v = -(h • fderiv ℝ (rk4Incr h) y v) := by
        have : v + h • fderiv ℝ (rk4Incr h) y v = 0 := by simpa using hv
        exact eq_neg_of_add_eq_zero_left this
      have : ‖v‖ ≤ h * K' * ‖v‖ := by
        calc ‖v‖ = h * ‖fderiv ℝ (rk4Incr h) y v‖ := by
              conv_lhs => rw [hv']
              rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hh0]
          _ ≤ h * (K' * ‖v‖) := by
              gcongr
              exact ((fderiv ℝ (rk4Incr h) y).le_opNorm v).trans
                (mul_le_mul_of_nonneg_right (hbound y hy) (norm_nonneg v))
          _ = h * K' * ‖v‖ := by ring
      have : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
      exact hv0 (norm_eq_zero.1 this)
    set S := ball x 1 ∩ rk4 h ⁻¹' Z'
    have hSm : MeasurableSet S :=
      measurableSet_ball.inter ((continuous_rk4 h).measurable (measurableSet_toMeasurable _ _))
    have himg : volume (rk4 h '' S) = 0 := by
      refine measure_mono_null ?_ (show volume Z' = 0 by rw [measure_toMeasurable]; exact hZ)
      rintro _ ⟨y, hy, rfl⟩
      exact hy.2
    have hfd : ∀ y ∈ S, HasFDerivWithinAt (rk4 h)
        (ContinuousLinearMap.id ℝ E3 + h • fderiv ℝ (rk4Incr h) y) S y :=
      fun y _ => (hderiv y).hasFDerivWithinAt
    have hint := lintegral_abs_det_fderiv_eq_addHaar_image volume hSm hfd
      (hinj.mono inter_subset_left)
    rw [himg, lintegral_eq_zero_iff' (aemeasurable_ofReal_abs_det_fderivWithin volume hSm hfd)]
      at hint
    have hfalse : ∀ᵐ y ∂(volume.restrict S), False := by
      filter_upwards [hint, ae_restrict_mem hSm] with y hy hyS
      simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, abs_nonpos_iff] at hy
      exact hdet y hyS.1 hy
    rw [ae_iff] at hfalse
    simpa using hfalse
  obtain ⟨t, ht⟩ := hU.elim_finite_subcover (fun x : U => ball (x : E3) 1) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self one_pos⟩)
  refine measure_mono_null (t := ⋃ i ∈ t, ball (i : E3) 1 ∩ rk4 h ⁻¹' Z') ?_
    ((measure_biUnion_null_iff t.countable_toSet).2 fun i _ => hball i i.2)
  rintro y ⟨hyU, hyZ⟩
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht hyU)
  exact mem_iUnion₂.2 ⟨i, hi, hyi, subset_toMeasurable _ _ hyZ⟩

end LorenzMap
