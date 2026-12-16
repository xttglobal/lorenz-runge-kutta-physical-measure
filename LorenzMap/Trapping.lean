/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LorenzMap.Hypotheses

/-!
# The Runge–Kutta map maps a sublevel set of the Lyapunov function into its interior

Smoothness of the Lorenz field and of the Runge–Kutta increment, and the first assertion of
Proposition 4.2(c): for a compact sublevel set `U = {V ≤ c}` of a `C¹` function `V` that
decreases strictly along the Lorenz field on `{c/2 ≤ V ≤ c}`, `V(Φ_h x) < c` for `x ∈ U` and small
`h > 0`, so `Φ_h(U) ⊂ int U`. In the final theorem `V` is the Lyapunov function of
`FlowAndLyapunov`. Proved in full.
-/

open MeasureTheory Filter Topology Set Metric

noncomputable section

namespace LorenzMap

@[fun_prop]
lemma contDiff_lorenz : ContDiff ℝ ⊤ lorenz := by
  unfold lorenz
  rw [contDiff_piLp]
  intro i
  fin_cases i <;> simp <;> fun_prop

@[fun_prop]
lemma continuous_lorenz : Continuous lorenz := contDiff_lorenz.continuous

lemma contDiff_rk4Incr : ContDiff ℝ ⊤ (fun p : ℝ × E3 => rk4Incr p.1 p.2) := by
  unfold rk4Incr
  fun_prop

lemma continuous_rk4Incr : Continuous (fun p : ℝ × E3 => rk4Incr p.1 p.2) :=
  contDiff_rk4Incr.continuous

lemma rk4Incr_zero (x : E3) : rk4Incr 0 x = lorenz x := by
  simp only [rk4Incr, zero_div, zero_smul, add_zero]
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

lemma continuous_rk4 (h : ℝ) : Continuous (rk4 h) := by
  unfold rk4 rk4Incr
  fun_prop

/-- **Proposition 4.2(c), first assertion.** For a `C¹` function `V` whose sublevel set
`U = {V ≤ c}` (`c > 0`) is compact and which decreases strictly along the Lorenz field on
`{c/2 ≤ V ≤ c}`, there is `h₀ > 0` with `V (Φ_h x) < c` for `x ∈ U`, `0 < h < h₀`. -/
theorem rk4_sublevel {V : E3 → ℝ} {c : ℝ} (hc : 0 < c) (hV : ContDiff ℝ 1 V)
    (hU : IsCompact {x | V x ≤ c})
    (hdec : ∀ x, c / 2 ≤ V x → V x ≤ c → fderiv ℝ V x (lorenz x) < 0) :
    ∃ h₀ > 0, ∀ h, 0 < h → h < h₀ → ∀ x, V x ≤ c → V (rk4 h x) < c := by
  set U := {x | V x ≤ c}
  set Ψ : ℝ × E3 → E3 := fun p => rk4Incr p.1 p.2
  set G : ℝ × ℝ × E3 → ℝ := fun p => fderiv ℝ V (p.2.2 + p.1 • Ψ (p.2.1, p.2.2)) (Ψ (p.2.1, p.2.2))
  have hΨ : Continuous Ψ := continuous_rk4Incr
  have hDV : Continuous (fderiv ℝ V) := hV.continuous_fderiv one_ne_zero
  have hG : Continuous G := by
    refine (hDV.comp ?_).clm_apply ?_
    · exact continuous_snd.snd.add (continuous_fst.smul (hΨ.comp (continuous_snd.fst.prodMk continuous_snd.snd)))
    · exact hΨ.comp (continuous_snd.fst.prodMk continuous_snd.snd)
  set K3 := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ U)
  have hK3 : IsCompact K3 := isCompact_Icc.prod (isCompact_Icc.prod hU)
  -- a bound on `|G|`
  obtain ⟨B, hB⟩ := hK3.exists_bound_of_continuousOn hG.continuousOn
  -- a negative bound on `G(0,0,·)` on `A = {c/2 ≤ V ≤ c}`
  set A := {x | V x ≤ c} ∩ {x | c / 2 ≤ V x}
  have hA : IsCompact A := hU.inter_right (isClosed_le continuous_const hV.continuous)
  have hm : ∃ m > 0, ∀ x ∈ A, G (0, 0, x) ≤ -m := by
    rcases A.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    have hc0 : Continuous fun x : E3 => G (0, 0, x) :=
      hG.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    obtain ⟨x₀, hx₀, hmax⟩ := hA.exists_isMaxOn hne hc0.continuousOn
    have hneg : G (0, 0, x₀) < 0 := by
      simp only [G, Ψ, zero_smul, add_zero, rk4Incr_zero]
      exact hdec x₀ hx₀.2 hx₀.1
    refine ⟨-G (0, 0, x₀), by linarith, fun x hx => ?_⟩
    have := hmax hx
    simp only [mem_setOf_eq] at this
    linarith
  obtain ⟨m, hm0, hmA⟩ := hm
  -- uniform continuity of `G` on `K3`
  obtain ⟨δ, hδ, hδG⟩ := Metric.uniformContinuousOn_iff.1
    (hK3.uniformContinuousOn_of_continuous hG.continuousOn) (m / 2) (by positivity)
  set B' := max B 0 + 1
  have hB'0 : 0 < B' := by positivity
  refine ⟨min (min δ 1) (c / (2 * B')), lt_min (lt_min hδ one_pos) (by positivity), ?_⟩
  intro h hh0 hh x hx
  have hh1 : h < min δ 1 := lt_of_lt_of_le hh (min_le_left _ _)
  have hhδ : h < δ := lt_of_lt_of_le hh1 (min_le_left _ _)
  have hh1' : h < 1 := lt_of_lt_of_le hh1 (min_le_right _ _)
  have hhB : h < c / (2 * B') := lt_of_lt_of_le hh (min_le_right _ _)
  -- mean value theorem along the segment
  set w := h • Ψ (h, x)
  have hderiv : ∀ t, HasDerivAt (fun t : ℝ => V (x + t • w)) (fderiv ℝ V (x + t • w) w) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => x + t • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add x
    exact ((hV.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t h1
  obtain ⟨t, ht, hteq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => V (x + t • w))
    (fun t => fderiv ℝ V (x + t • w) w) zero_lt_one
    (Continuous.continuousOn (by fun_prop)) (fun t _ => hderiv t)
  simp only [one_smul, zero_smul, add_zero, sub_zero, div_one] at hteq
  have hGt : fderiv ℝ V (x + t • w) w = h * G (t * h, h, x) := by
    simp only [G, w, Ψ, map_smul, smul_eq_mul, smul_smul]
  have hmem : (t * h, h, x) ∈ K3 := ⟨⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩,
    ⟨hh0.le, hh1'.le⟩, hx⟩
  have hdiff : V (rk4 h x) - V x = h * G (t * h, h, x) := by
    rw [← hGt, hteq]; rfl
  by_cases hxA : c / 2 ≤ V x
  · have h0mem : ((0 : ℝ), (0 : ℝ), x) ∈ K3 := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, hx⟩
    have hd : dist (t * h, h, x) (0, 0, x) < δ := by
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq, Real.dist_eq]
      simp only [sub_zero]
      rw [abs_of_nonneg (by nlinarith [ht.1]), abs_of_pos hh0]
      refine max_lt (by nlinarith [ht.2]) (max_lt hhδ hδ)
    have := hδG _ hmem _ h0mem hd
    rw [Real.dist_eq] at this
    have hG0 := hmA x ⟨hx, hxA⟩
    have hGneg : G (t * h, h, x) < 0 := by linarith [(abs_lt.1 this).2]
    nlinarith
  · push Not at hxA
    have hGB : G (t * h, h, x) ≤ B' := by
      have := hB _ hmem
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self (G (t * h, h, x)), le_max_left B 0]
    have : h * G (t * h, h, x) < c / 2 := by
      calc h * G (t * h, h, x) ≤ h * B' := mul_le_mul_of_nonneg_left hGB hh0.le
        _ < c / (2 * B') * B' := by gcongr
        _ = c / 2 := by field_simp
    linarith

end LorenzMap
