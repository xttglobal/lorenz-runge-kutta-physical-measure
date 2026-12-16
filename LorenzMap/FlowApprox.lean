/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LorenzMap.Convergence

/-!
# Uniform convergence `Φ_h^{⌊t/h⌋} → φ^t`, and flow invariance of limits of `μ_h`

The `C⁰` part of Proposition 4.3 (`Φ_h^{⌊t/h⌋} → φ^t` uniformly on `U`, for each `t ≥ 0`) and
its use in the proof of Lemma 10.5: every weak-* cluster point of the invariant measures
`μ_h` (carried by `U`) is invariant under the flow. Proved in full (consistency of the Runge–Kutta
step to first order, a discrete Gronwall inequality, continuity of the flow); no rate is claimed.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace LorenzMap

lemma continuous_fderiv_rk4Incr : Continuous fun p : ℝ × E3 => fderiv ℝ (rk4Incr p.1) p.2 := by
  have hu : ContDiff ℝ ⊤ (fun q : (ℝ × E3) × E3 => rk4Incr q.1.1 q.2) := by
    unfold rk4Incr; fun_prop
  exact (ContDiff.fderiv (f := fun (p : ℝ × E3) (y : E3) => rk4Incr p.1 y) (n := 0) hu
    contDiff_snd (by simp)).continuous

/-- Mean value bound along a forward orbit of the semiflow. -/
lemma flow_mvt {φ : ℝ → E3 → E3}
    (hode : ∀ x, ∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun s => φ s x) (lorenz (φ t x)) (Ici 0) t)
    (hcont : ContinuousOn (fun q : ℝ × E3 => φ q.1 q.2) (Ici 0 ×ˢ univ))
    (h0 : ∀ x, φ 0 x = x) {z w : E3} {r C : ℝ} (hr : 0 ≤ r)
    (hb : ∀ s ∈ Ico (0 : ℝ) r, ‖lorenz (φ s z) - w‖ ≤ C) :
    ‖φ r z - z - r • w‖ ≤ C * r := by
  have hG : ContinuousOn (fun s => φ s z - s • w) (Icc 0 r) := by
    refine ContinuousOn.sub ?_ (continuous_id.smul continuous_const).continuousOn
    exact hcont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs => ⟨hs.1, trivial⟩
  have hG' : ∀ s ∈ Ico (0 : ℝ) r, HasDerivWithinAt (fun s => φ s z - s • w)
      (lorenz (φ s z) - w) (Ici s) s := by
    intro s hs
    have h1 := (hode z s hs.1).mono (Ici_subset_Ici.2 hs.1)
    have h2 : HasDerivWithinAt (fun s : ℝ => s • w) w (Ici s) s := by
      simpa using (hasDerivWithinAt_id s (Ici s)).smul_const w
    exact h1.sub h2
  have := norm_image_sub_le_of_norm_deriv_right_le_segment hG hG' hb r ⟨hr, le_rfl⟩
  rw [h0 z, zero_smul, sub_zero, sub_right_comm, sub_zero] at this
  exact this

/-- **Proposition 4.3, `C⁰` part.** For `t ≥ 0`, `Φ_h^{⌊t/h⌋}(x) → φ^t(x)` uniformly for `x ∈ U` as
`h → 0⁺`, for a compact `U` that `Φ_h` maps into itself for small `h`. -/
theorem rk4_iterate_tendsto_flow {φ : ℝ → E3 → E3}
    (hode : ∀ x, ∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun s => φ s x) (lorenz (φ t x)) (Ici 0) t)
    (hcont : ContinuousOn (fun q : ℝ × E3 => φ q.1 q.2) (Ici 0 ×ˢ univ))
    (h0 : ∀ x, φ 0 x = x)
    (hadd : ∀ x, ∀ s ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), φ (s + t) x = φ t (φ s x))
    {U : Set E3} (hU : IsCompact U) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hmaps : ∀ h, 0 < h → h < h₀ → MapsTo (rk4 h) U U) {t : ℝ} (ht : 0 ≤ t) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ U, ‖(rk4 h)^[⌊t / h⌋₊] x - φ t x‖ < ε := by
  -- the compact set of flow points
  set K' := (fun q : ℝ × E3 => φ q.1 q.2) '' (Icc 0 (t + 1) ×ˢ U) with hK'def
  have hK' : IsCompact K' := (isCompact_Icc.prod hU).image_of_continuousOn
    (hcont.mono fun q hq => ⟨hq.1.1, trivial⟩)
  have hUK : U ⊆ K' := fun x hx => ⟨(0, x), ⟨⟨le_rfl, by linarith⟩, hx⟩, h0 x⟩
  have hflowK : ∀ x ∈ U, ∀ s, 0 ≤ s → s ≤ t + 1 → φ s x ∈ K' := fun x hx s hs hs' =>
    ⟨(s, x), ⟨⟨hs, hs'⟩, hx⟩, rfl⟩
  obtain ⟨R, hR⟩ := hK'.isBounded.subset_closedBall 0
  set B := closedBall (0 : E3) R
  have hB : IsCompact B := isCompact_closedBall 0 R
  -- Lipschitz bound for `Ψ_h` on `B`
  obtain ⟨L, hL⟩ := (isCompact_Icc.prod hB).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ B) continuous_fderiv_rk4Incr.continuousOn
  set L' := max L 0 with hL'
  have hL'0 : 0 ≤ L' := le_max_right _ _
  have hlip : ∀ h ∈ Icc (0 : ℝ) 1, ∀ y ∈ B, ∀ z ∈ B,
      ‖rk4Incr h y - rk4Incr h z‖ ≤ L' * ‖y - z‖ := by
    intro h hh y hy z hz
    have hd : ∀ w, DifferentiableAt ℝ (rk4Incr h) w := fun w =>
      ((contDiff_rk4Incr_left h).differentiable (by simp)) w
    exact (convex_closedBall (0 : E3) R).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hd w) (fun w hw => (hL (h, w) ⟨hh, hw⟩).trans (le_max_left _ _)) hz hy
  -- bound on `|f|` on `K'`
  obtain ⟨Mf, hMf⟩ := hK'.exists_bound_of_continuousOn continuous_lorenz.continuousOn
  set Mf' := max Mf 0 + 1
  have hMf'0 : 0 < Mf' := by positivity
  -- the tolerance
  set E := (t + 1) * Real.exp (L' * (t + 1)) + 1
  have hE0 : 0 < E := by positivity
  set η := ε / (4 * E) with hη
  have hη0 : 0 < η := by positivity
  -- uniform continuity of `Ψ` in `h` (at `h = 0`, `Ψ_0 = f`) on `B`
  obtain ⟨δ₁, hδ₁, hUC1⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod hB).uniformContinuousOn_of_continuous
      (s := Icc (0 : ℝ) 1 ×ˢ B) continuous_rk4Incr.continuousOn) η hη0
  -- uniform continuity of `(s, z) ↦ f (φ s z)` on `[0, 1] × K'`
  have hfc : ContinuousOn (fun q : ℝ × E3 => lorenz (φ q.1 q.2)) (Icc 0 1 ×ˢ K') :=
    continuous_lorenz.comp_continuousOn (hcont.mono fun q hq => ⟨hq.1.1, trivial⟩)
  obtain ⟨δ₂, hδ₂, hUC2⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod hK').uniformContinuousOn_of_continuous hfc) η hη0
  -- the step size
  set δ := min (min (min δ₁ δ₂) (min 1 h₀)) (ε / (2 * Mf'))
  have hδ : 0 < δ := lt_min (lt_min (lt_min hδ₁ hδ₂) (lt_min one_pos hh₀)) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh x hx
  have hh0 := hh.1
  have hδ' : h < δ := hh.2
  have hhδ₁ : h < δ₁ := by
    have := min_le_left (min (min δ₁ δ₂) (min 1 h₀)) (ε / (2 * Mf'))
    have := min_le_left (min δ₁ δ₂) (min 1 h₀); have := min_le_left δ₁ δ₂; linarith
  have hhδ₂ : h < δ₂ := by
    have := min_le_left (min (min δ₁ δ₂) (min 1 h₀)) (ε / (2 * Mf'))
    have := min_le_left (min δ₁ δ₂) (min 1 h₀); have := min_le_right δ₁ δ₂; linarith
  have hh1 : h < 1 := by
    have := min_le_left (min (min δ₁ δ₂) (min 1 h₀)) (ε / (2 * Mf'))
    have := min_le_right (min δ₁ δ₂) (min 1 h₀); have := min_le_left (1 : ℝ) h₀; linarith
  have hhh₀ : h < h₀ := by
    have := min_le_left (min (min δ₁ δ₂) (min 1 h₀)) (ε / (2 * Mf'))
    have := min_le_right (min δ₁ δ₂) (min 1 h₀); have := min_le_right (1 : ℝ) h₀; linarith
  have hhM : h < ε / (2 * Mf') := lt_of_lt_of_le hδ' (min_le_right _ _)
  set n := ⌊t / h⌋₊
  have hnh : (n : ℝ) * h ≤ t := by
    have := Nat.floor_le (div_nonneg ht hh0.le)
    rwa [le_div_iff₀ hh0] at this
  have hnh' : t < (n : ℝ) * h + h := by
    have := Nat.lt_floor_add_one (t / h)
    rw [div_lt_iff₀ hh0] at this
    linarith
  -- local error at a flow point
  have hlocal : ∀ z ∈ K', ‖rk4 h z - φ h z‖ ≤ 2 * η * h := by
    intro z hz
    have hzB : z ∈ B := hR hz
    have h1 : ‖rk4Incr h z - lorenz z‖ ≤ η := by
      have := hUC1 (h, z) ⟨⟨hh0.le, hh1.le⟩, hzB⟩ (0, z) ⟨⟨le_rfl, zero_le_one⟩, hzB⟩ (by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hh0]
        exact max_lt hhδ₁ hδ₁)
      rw [dist_eq_norm, rk4Incr_zero] at this
      exact this.le
    have h2 : ‖φ h z - z - h • lorenz z‖ ≤ η * h := by
      refine flow_mvt hode hcont h0 hh0.le fun s hs => ?_
      have := hUC2 (s, z) ⟨⟨hs.1, by linarith [hs.2]⟩, hz⟩ (0, z) ⟨⟨le_rfl, zero_le_one⟩, hz⟩ (by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact max_lt (by linarith [hs.2]) hδ₂)
      rw [dist_eq_norm, h0] at this
      exact this.le
    have heq : rk4 h z - φ h z = h • (rk4Incr h z - lorenz z) - (φ h z - z - h • lorenz z) := by
      unfold rk4; rw [smul_sub]; abel
    rw [heq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh0]
    have := mul_le_mul_of_nonneg_left h1 hh0.le
    linarith
  -- discrete Gronwall
  have hgron : ∀ k ≤ n, ‖(rk4 h)^[k] x - φ (k * h) x‖ ≤
      k * h * (2 * η) * (1 + h * L') ^ k := by
    intro k
    induction k with
    | zero => intro _; simp [h0]
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      have hkh : (k : ℝ) * h ≤ t := by
        have : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
        have := mul_le_mul_of_nonneg_right this hh0.le
        linarith
      have hk1h : ((k : ℝ) + 1) * h ≤ t := by
        have : (k : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : k + 1 ≤ n)
        have := mul_le_mul_of_nonneg_right this hh0.le
        linarith
      have hyU : (rk4 h)^[k] x ∈ U := (hmaps h hh0 hhh₀).iterate k hx
      have hzK : φ (k * h) x ∈ K' := hflowK x hx _ (by positivity) (by linarith)
      have hstep : φ ((k + 1 : ℕ) * h) x = φ h (φ (k * h) x) := by
        push_cast; rw [add_mul, one_mul, hadd x _ (by positivity) h hh0.le]
      rw [Function.iterate_succ_apply', hstep]
      set y := (rk4 h)^[k] x
      set z := φ (k * h) x
      have hlipstep : ‖rk4 h y - rk4 h z‖ ≤ (1 + h * L') * ‖y - z‖ := by
        have : rk4 h y - rk4 h z = (y - z) + h • (rk4Incr h y - rk4Incr h z) := by
          unfold rk4; rw [smul_sub]; abel
        rw [this]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh0]
        have hyB : y ∈ B := hR (hUK hyU)
        have hzB : z ∈ B := hR hzK
        have := mul_le_mul_of_nonneg_left (hlip h ⟨hh0.le, hh1.le⟩ y hyB z hzB) hh0.le
        linarith
      have hpow : (1 : ℝ) ≤ (1 + h * L') ^ (k + 1) :=
        one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg hh0.le hL'0))
      calc ‖rk4 h y - φ h z‖ ≤ ‖rk4 h y - rk4 h z‖ + ‖rk4 h z - φ h z‖ :=
            norm_sub_le_norm_sub_add_norm_sub (rk4 h y) (rk4 h z) (φ h z)
        _ ≤ (1 + h * L') * (k * h * (2 * η) * (1 + h * L') ^ k) + 2 * η * h := by
            gcongr
            · exact hlipstep.trans (by gcongr)
            · exact hlocal z hzK
        _ = k * h * (2 * η) * (1 + h * L') ^ (k + 1) + 2 * η * h := by ring
        _ ≤ k * h * (2 * η) * (1 + h * L') ^ (k + 1) + 2 * η * h * (1 + h * L') ^ (k + 1) := by
            have := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 2 * η * h) hpow
            linarith
        _ = ((k + 1 : ℕ) : ℝ) * h * (2 * η) * (1 + h * L') ^ (k + 1) := by push_cast; ring
  -- the drift from `n h` to `t`
  have hdrift : ‖φ t x - φ (n * h) x‖ ≤ Mf' * h := by
    have hnh0 : (0 : ℝ) ≤ n * h := by positivity
    have ht' : t = n * h + (t - n * h) := by ring
    rw [ht', hadd x _ hnh0 _ (by linarith)]
    have := flow_mvt (z := φ (n * h) x) (w := 0) (C := Mf') hode hcont h0 (by linarith : 0 ≤ t - n * h)
      (fun s hs => by
        rw [sub_zero, ← hadd x _ hnh0 _ hs.1]
        have hmem := hflowK x hx (n * h + s) (by linarith [hs.1]) (by linarith [hs.2])
        exact (hMf _ hmem).trans (by linarith [le_max_left Mf 0]))
    simp only [smul_zero, sub_zero] at this
    calc _ ≤ Mf' * (t - n * h) := this
      _ ≤ Mf' * h := by gcongr; linarith
  -- assembling
  have hgn := hgron n le_rfl
  have hexp : (1 + h * L') ^ n ≤ Real.exp (L' * (t + 1)) := by
    calc (1 + h * L') ^ n ≤ (Real.exp (h * L')) ^ n := by
          gcongr; linarith [Real.add_one_le_exp (h * L')]
      _ = Real.exp (n * h * L') := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (L' * (t + 1)) := by
          apply Real.exp_le_exp.2
          have := mul_le_mul_of_nonneg_right (hnh.trans (by linarith : t ≤ t + 1)) hL'0
          linarith
  have hfirst : ‖(rk4 h)^[n] x - φ (n * h) x‖ ≤ ε / 2 := by
    refine hgn.trans ?_
    calc (n : ℝ) * h * (2 * η) * (1 + h * L') ^ n ≤ (t + 1) * (2 * η) * Real.exp (L' * (t + 1)) := by
          gcongr; linarith
      _ = 2 * η * ((t + 1) * Real.exp (L' * (t + 1))) := by ring
      _ ≤ 2 * η * E := by gcongr; linarith
      _ = ε / 2 := by rw [hη]; field_simp; ring
  have hsecond : Mf' * h < ε / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hhM
    linarith
  calc ‖(rk4 h)^[n] x - φ t x‖ ≤ ‖(rk4 h)^[n] x - φ (n * h) x‖ + ‖φ (n * h) x - φ t x‖ :=
        norm_sub_le_norm_sub_add_norm_sub ((rk4 h)^[n] x) (φ (n * h) x) (φ t x)
    _ < ε / 2 + ε / 2 := by
        rw [norm_sub_rev (φ (n * h) x)]
        linarith
    _ = ε := by ring

lemma mapClusterPt_eq_of_tendsto {α β : Type*} [TopologicalSpace β] [T2Space β] {l : Filter α}
    {f : α → β} {y z : β} (hc : MapClusterPt y l f) (ht : Tendsto f l (𝓝 z)) : y = z := by
  by_contra hne
  have hd : Disjoint (𝓝 y) (𝓝 z) := disjoint_nhds_nhds.2 hne
  have hbot : 𝓝 y ⊓ map f l = ⊥ := le_bot_iff.1 ((inf_le_inf_left _ ht).trans hd.le_bot)
  exact (ClusterPt.neBot hc).ne hbot

lemma isInvariant_iterate {Φ : E3 → E3} (hΦ : Continuous Φ) {ν : ProbabilityMeasure E3}
    (hinv : IsInvariant Φ ν) (n : ℕ) : IsInvariant (Φ^[n]) ν := by
  induction n with
  | zero => simp [IsInvariant, Measure.map_id]
  | succ n ih =>
    unfold IsInvariant at *
    rw [Function.iterate_succ, ← Measure.map_map (hΦ.iterate n).measurable hΦ.measurable, hinv, ih]

/-- **Lemma 10.5, flow invariance of `μ′`.** Every weak-* cluster point, as `h → 0⁺`, of
`Φ_h`-invariant probability measures carried by a compact `U` with `Φ_h(U) ⊂ U` is invariant under
the flow, given the `C⁰` part of Proposition 4.3. -/
theorem isInvariant_of_clusterPt {φ : ℝ → E3 → E3} (hφt : ∀ t ≥ (0 : ℝ), Continuous (φ t))
    {U : Set E3} (hU : IsCompact U) {ν : ℝ → ProbabilityMeasure E3}
    (hcar : ∀ᶠ h in 𝓝[>] (0 : ℝ), (ν h : Measure E3) U = 1 ∧ IsInvariant (rk4 h) (ν h) ∧
      MapsTo (rk4 h) U U)
    (happrox : ∀ t ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ U,
      ‖(rk4 h)^[⌊t / h⌋₊] x - φ t x‖ < ε)
    {μ' : ProbabilityMeasure E3} (hμ' : MapClusterPt μ' (𝓝[>] 0) ν) :
    ∀ t ≥ (0 : ℝ), IsInvariant (φ t) μ' := by
  intro t ht
  unfold IsInvariant
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map (hφt t ht).aemeasurable g.continuous.aestronglyMeasurable]
  set gφ : E3 →ᵇ ℝ := g.compContinuous ⟨φ t, hφt t ht⟩
  set F : ProbabilityMeasure E3 → ℝ := fun P =>
    ∫ x, gφ x ∂(P : Measure E3) - ∫ x, g x ∂(P : Measure E3)
  have hF : Continuous F := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction gφ).sub
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g)
  have hlim : Tendsto (F ∘ ν) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set C := U ∪ φ t '' U
    have hC : IsCompact C := hU.union (hU.image (hφt t ht))
    obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuousOn_iff.1
      (hC.uniformContinuousOn_of_continuous g.continuous.continuousOn) (ε / 2) (by positivity)
    filter_upwards [hcar, happrox t ht δ hδ] with h ⟨hU1, hinv, hmaps⟩ happ
    have hrk : Continuous (rk4 h) := continuous_rk4 h
    have hinvn := isInvariant_iterate hrk hinv ⌊t / h⌋₊
    unfold IsInvariant at hinvn
    have hgn : ∫ x, g x ∂(ν h : Measure E3) =
        ∫ x, g ((rk4 h)^[⌊t / h⌋₊] x) ∂(ν h : Measure E3) := by
      conv_lhs => rw [← hinvn]
      rw [integral_map (hrk.iterate _).aemeasurable g.continuous.aestronglyMeasurable]
    have hae : ∀ᵐ x ∂(ν h : Measure E3), x ∈ U := by
      rw [ae_iff]
      have : {x | x ∉ U} = Uᶜ := rfl
      rw [this, measure_compl hU.isClosed.measurableSet (measure_ne_top _ _), measure_univ, hU1,
        tsub_self]
    have hbd : ∀ᵐ x ∂(ν h : Measure E3), ‖g (φ t x) - g ((rk4 h)^[⌊t / h⌋₊] x)‖ ≤ ε / 2 := by
      filter_upwards [hae] with x hx
      have hd : dist (φ t x) ((rk4 h)^[⌊t / h⌋₊] x) < δ := by
        rw [dist_eq_norm, norm_sub_rev]; exact happ x hx
      rw [← dist_eq_norm]
      exact (hUC _ (Or.inr ⟨x, hx, rfl⟩) _ (Or.inl (hmaps.iterate _ hx)) hd).le
    have hFeq : F (ν h) = ∫ x, (g (φ t x) - g ((rk4 h)^[⌊t / h⌋₊] x)) ∂(ν h : Measure E3) := by
      simp only [F, gφ, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
      rw [hgn]
      exact (integral_sub (gφ.integrable _)
        ((g.compContinuous ⟨_, hrk.iterate ⌊t / h⌋₊⟩).integrable _)).symm
    have := norm_integral_le_of_norm_le_const hbd
    rw [probReal_univ, mul_one, ← hFeq] at this
    simp only [Function.comp_apply, dist_zero_right, Real.norm_eq_abs]
    rw [Real.norm_eq_abs] at this
    linarith
  have hzero := mapClusterPt_eq_of_tendsto (hμ'.continuousAt_comp hF.continuousAt) hlim
  simp only [F, gφ, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at hzero
  linarith

end LorenzMap
