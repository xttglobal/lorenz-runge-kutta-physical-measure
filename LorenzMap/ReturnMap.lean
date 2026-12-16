/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LorenzMap.LeafSpace
import LorenzMap.Trapping

/-!
# Continuity of the return map on `N ∖ Γ`

Lemma 12.1(c), the continuity of `R` on `N ∖ Γ` (with the continuity of the return time
`τ`). Proved from `FlowAndLyapunov` (`flow_zero`, `flow_ode`, `flow_cont`, `flow_diff`),
`TuckerSection` (`first_return`, `R_maps`) and `Itinerary` (`N ⊂ {xy < 72}`, `N_R` a closed disc,
so `N` is compact). Nothing is added to `FlowAndLyapunov`.

The argument, at `q ∈ N ∖ Γ` with first downward crossing at `τ(q) > 0`:
* every point of `N` lies on `{z = 27}` with `ż = xy − 72 < 0` there;
* *not later*: `ż < 0` on a neighbourhood of `(τ(q), q)`; `z(φ^s q)` is strictly decreasing near
  `τ(q)`, so for `w` near `q` the orbit of `w` crosses `{z = 27}` downward at a time within `ε` of
  `τ(q)` (intermediate value theorem), and the first crossing `τ(w)` is at most that time;
* *not earlier*: `ż < 0` near `(0, q)` in forward time, so `τ(w) ≥ η′` for `w ∈ N` near `q`; and
  for `s ∈ [η′, τ(q) − ε]`, `φ^s q ∉ N` (a point of `N` on the orbit before `τ(q)` would be an
  earlier downward crossing), so by the tube lemma `φ^s w ∉ N` for `w` near `q` and all such `s`,
  while `φ^{τ(w)} w = R(w) ∈ N` by `TuckerSection`;
* so `τ` is continuous at `q` relative to `N ∖ Γ`, and `R = φ^τ` with `φ` jointly continuous.
-/

open Filter Topology Set Metric

noncomputable section

namespace LorenzMap

variable {φ : ℝ → E3 → E3} {Λ : Set E3} {V : E3 → ℝ} {c₀ : ℝ} {sd : SecData}

lemma lorenz_two (p : E3) : lorenz p 2 = p 0 * p 1 - 8 / 3 * p 2 := by
  simp [lorenz]

lemma continuous_coord2 : Continuous (fun p : E3 => p 2) := by fun_prop

/-- Every point of `N` lies on `{z = 27}`. -/
lemma Nall_z {p : E3} (hp : p ∈ sd.Nall) : p 2 = 27 := by
  simp only [SecData.Nall, SecData.N, mem_union, mem_image, mem_iUnion] at hp
  rcases hp with ⟨uv, -, h⟩ | ⟨p', ⟨uv, -, h⟩, rfl⟩
  · exact h.1
  · simpa [symS] using h.1

/-- `ż = xy − 72 < 0` on `N` (Computation 2.8: `N ⊂ {xy < 72}`; Remark 2.7(a)). -/
lemma Nall_zdot (hIt : Itinerary φ sd) {p : E3} (hp : p ∈ sd.Nall) : lorenz p 2 < 0 := by
  rw [lorenz_two, Nall_z hp]; linarith [hIt.N_xy p hp]

/-- A point of `N` on the forward orbit is a downward crossing of `{z = 27}`. -/
lemma downCross_of_mem (hIt : Itinerary φ sd) {w : E3} {s : ℝ} (h : φ s w ∈ sd.Nall) :
    DownCross φ w s :=
  ⟨Nall_z h, Nall_zdot hIt h⟩

lemma flow_z_contOn (hFL : FlowAndLyapunov φ Λ V c₀) :
    ContinuousOn (fun p : ℝ × E3 => (φ p.1 p.2) 2) (Ici 0 ×ˢ univ) :=
  continuous_coord2.comp_continuousOn hFL.flow_cont

lemma flow_zdot_contOn (hFL : FlowAndLyapunov φ Λ V c₀) :
    ContinuousOn (fun p : ℝ × E3 => lorenz (φ p.1 p.2) 2) (Ici 0 ×ˢ univ) :=
  (continuous_coord2.comp continuous_lorenz).comp_continuousOn hFL.flow_cont

lemma flow_z_hasDerivAt (hFL : FlowAndLyapunov φ Λ V c₀) (w : E3) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => (φ s w) 2) (lorenz (φ t w) 2) t := by
  have h := (hFL.flow_ode w t ht.le).hasDerivAt (Ici_mem_nhds ht)
  exact (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h

lemma flow_z_contOn_time (hFL : FlowAndLyapunov φ Λ V c₀) (w : E3) {a b : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (fun s => (φ s w) 2) (Icc a b) :=
  (flow_z_contOn hFL).comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hs => ⟨le_trans ha hs.1, mem_univ _⟩)

/-- `z(φ^s w)` is strictly decreasing on a time interval in `[0, ∞)` on which `ż < 0`. -/
lemma flow_z_strictAntiOn (hFL : FlowAndLyapunov φ Λ V c₀) (w : E3) {a b : ℝ} (ha : 0 ≤ a)
    (hneg : ∀ s ∈ Icc a b, lorenz (φ s w) 2 < 0) :
    StrictAntiOn (fun s => (φ s w) 2) (Icc a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b) (flow_z_contOn_time hFL w ha) ?_
  intro s hs
  rw [interior_Icc] at hs
  rw [(flow_z_hasDerivAt hFL w (lt_of_le_of_lt ha hs.1)).deriv]
  exact hneg s (Ioo_subset_Icc_self hs)

/-- The return time `τ` is continuous at every `q ∈ N ∖ Γ`, relative to `N ∖ Γ`. -/
theorem tau_continuousWithinAt (hFL : FlowAndLyapunov φ Λ V c₀) (hTS : TuckerSection φ Λ sd) (hIt : Itinerary φ sd)
    {q : E3} (hq : q ∈ sd.Nall \ sd.Γ φ) :
    ContinuousWithinAt sd.τ (sd.Nall \ sd.Γ φ) q := by
  obtain ⟨hτpos, ⟨hz27, hzd⟩, -, hfirst⟩ := hTS.first_return q hq
  have hNc : IsClosed sd.Nall := (Nall_compact hIt).isClosed
  have hqN : q ∈ sd.Nall := hq.1
  -- `ż < 0` near `(τ q, q)`
  obtain ⟨η, hη, hneg⟩ : ∃ η > 0, ∀ s w, |s - sd.τ q| < η → dist w q < η →
      lorenz (φ s w) 2 < 0 := by
    have hmem : Ici (0 : ℝ) ×ˢ (univ : Set E3) ∈ 𝓝 (sd.τ q, q) :=
      prod_mem_nhds (Ici_mem_nhds hτpos) univ_mem
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
      (((flow_zdot_contOn hFL).continuousAt hmem).tendsto.eventually (gt_mem_nhds hzd))
    refine ⟨ε, hε, fun s w hs hw => @h (s, w) ?_⟩
    rw [Prod.dist_eq]
    exact max_lt (by rwa [Real.dist_eq]) hw
  -- `ż < 0` near `(0, q)`, forward in time
  obtain ⟨η', hη', hneg0⟩ : ∃ η' > 0, ∀ s w, 0 ≤ s → s < η' → dist w q < η' →
      lorenz (φ s w) 2 < 0 := by
    have h0 : lorenz (φ 0 q) 2 < 0 := by rw [hFL.flow_zero]; exact Nall_zdot hIt hqN
    have hcw := flow_zdot_contOn hFL (0, q) ⟨self_mem_Ici, mem_univ _⟩
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 (hcw.eventually (gt_mem_nhds h0)))
    refine ⟨ε, hε, fun s w hs0 hs hw => @h (s, w) ?_ ⟨hs0, mem_univ _⟩⟩
    rw [Prod.dist_eq]
    refine max_lt ?_ hw
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]
    exact hs
  -- points of `N ∖ Γ` near `q` have `τ ≥ η'`
  have hτlow : ∀ w ∈ sd.Nall \ sd.Γ φ, dist w q < η' → η' ≤ sd.τ w := by
    intro w hw hwq
    obtain ⟨hτw, ⟨hzw, -⟩, -, -⟩ := hTS.first_return w hw
    by_contra hlt
    push Not at hlt
    have hanti := flow_z_strictAntiOn (a := 0) (b := sd.τ w) hFL w le_rfl
      (fun s hs => hneg0 s w hs.1 (lt_of_le_of_lt hs.2 hlt) hwq)
    have := hanti ⟨le_rfl, hτw.le⟩ ⟨hτw.le, le_rfl⟩ hτw
    dsimp only at this
    rw [hzw, hFL.flow_zero, Nall_z hw.1] at this
    exact lt_irrefl _ this
  -- not earlier
  have hlow : ∀ a < sd.τ q, ∀ᶠ w in 𝓝[sd.Nall \ sd.Γ φ] q, a < sd.τ w := by
    intro a ha
    have hK : ∀ᶠ w in 𝓝 q, ∀ s ∈ Icc η' a, φ s w ∉ sd.Nall := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
      have hs0 : 0 < s := lt_of_lt_of_le hη' hs.1
      have hsN : φ s q ∉ sd.Nall := fun h =>
        hfirst s ⟨hs0, lt_of_le_of_lt hs.2 ha⟩ (downCross_of_mem hIt h)
      have hmem : Ici (0 : ℝ) ×ˢ (univ : Set E3) ∈ 𝓝 (s, q) :=
        prod_mem_nhds (Ici_mem_nhds hs0) univ_mem
      have hc : ContinuousAt (fun z : E3 × ℝ => φ z.2 z.1) (q, s) :=
        ContinuousAt.comp (g := fun p : ℝ × E3 => φ p.1 p.2) (f := Prod.swap)
          (hFL.flow_cont.continuousAt hmem) continuous_swap.continuousAt
      exact hc.tendsto.eventually (hNc.isOpen_compl.eventually_mem hsN)
    have hB : ∀ᶠ w in 𝓝 q, dist w q < η' :=
      Metric.eventually_nhds_iff.2 ⟨η', hη', fun _ h => h⟩
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hK, hB] with w hwK hwB hw
    have h1 := hτlow w hw hwB
    by_contra hle
    push Not at hle
    refine hwK (sd.τ w) ⟨h1, hle⟩ ?_
    rw [← (hTS.first_return w hw).2.2.1]
    exact hTS.R_maps w hw
  -- not later
  have hup : ∀ b > sd.τ q, ∀ᶠ w in 𝓝[sd.Nall \ sd.Γ φ] q, sd.τ w < b := by
    intro b hb
    set m := min (min (b - sd.τ q) η) (sd.τ q) with hm
    have hmpos : 0 < m := lt_min (lt_min (sub_pos.2 hb) hη) hτpos
    set ε₁ := m / 2 with hε₁
    have hε₁pos : 0 < ε₁ := half_pos hmpos
    have hε₁m : ε₁ < m := half_lt_self hmpos
    have hε₁b : ε₁ < b - sd.τ q :=
      lt_of_lt_of_le hε₁m (le_trans (min_le_left _ _) (min_le_left _ _))
    have hε₁η : ε₁ < η :=
      lt_of_lt_of_le hε₁m (le_trans (min_le_left _ _) (min_le_right _ _))
    have hε₁τ : ε₁ < sd.τ q := lt_of_lt_of_le hε₁m (min_le_right _ _)
    set t₁ := sd.τ q - ε₁ with ht₁def
    set t₂ := sd.τ q + ε₁ with ht₂def
    have ht₁ : 0 < t₁ := by rw [ht₁def]; linarith
    have hnegI : ∀ w, dist w q < η → ∀ s ∈ Icc t₁ t₂, lorenz (φ s w) 2 < 0 := by
      intro w hw s hs
      refine hneg s w ?_ hw
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have hantiq := flow_z_strictAntiOn (a := t₁) (b := t₂) hFL q ht₁.le
      (hnegI q (by rw [dist_self]; exact hη))
    have hz1 : 27 < (φ t₁ q) 2 := by
      have := hantiq ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
        (show t₁ < sd.τ q by linarith)
      dsimp only at this
      rwa [hz27] at this
    have hz2 : (φ t₂ q) 2 < 27 := by
      have := hantiq ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
        (show sd.τ q < t₂ by linarith)
      dsimp only at this
      rwa [hz27] at this
    have hct : ∀ t ≥ (0 : ℝ), Continuous (fun w => (φ t w) 2) :=
      fun t ht => continuous_coord2.comp (hFL.flow_diff t ht).continuous
    have hc1 : ∀ᶠ w in 𝓝 q, 27 < (φ t₁ w) 2 :=
      (hct t₁ ht₁.le).continuousAt.tendsto.eventually (lt_mem_nhds hz1)
    have hc2 : ∀ᶠ w in 𝓝 q, (φ t₂ w) 2 < 27 :=
      (hct t₂ (by linarith)).continuousAt.tendsto.eventually (gt_mem_nhds hz2)
    have hB : ∀ᶠ w in 𝓝 q, dist w q < η :=
      Metric.eventually_nhds_iff.2 ⟨η, hη, fun _ h => h⟩
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hc1, hc2, hB] with w hw1 hw2 hwB hw
    obtain ⟨s, hs, hsz⟩ := intermediate_value_Icc' (by linarith : t₁ ≤ t₂)
      (flow_z_contOn_time hFL w ht₁.le) ⟨hw2.le, hw1.le⟩
    have hdc : DownCross φ w s := ⟨hsz, hnegI w hwB s hs⟩
    obtain ⟨-, -, -, hfw⟩ := hTS.first_return w hw
    have hle : sd.τ w ≤ s := by
      by_contra h
      push Not at h
      exact hfw s ⟨lt_of_lt_of_le ht₁ hs.1, h⟩ hdc
    linarith [hs.2]
  exact tendsto_order.2 ⟨hlow, hup⟩

/-- **Lemma 12.1(c), continuity of the return map**: `R` is continuous at every
`q ∈ N ∖ Γ`, relative to `N ∖ Γ`. Proved from `FlowAndLyapunov`, `TuckerSection` and
`Itinerary`. -/
theorem returnMap_continuousWithinAt (hFL : FlowAndLyapunov φ Λ V c₀) (hTS : TuckerSection φ Λ sd)
    (hIt : Itinerary φ sd) :
    ∀ x ∈ sd.Nall \ sd.Γ φ, ContinuousWithinAt sd.R (sd.Nall \ sd.Γ φ) x := by
  intro q hq
  have hτ := tau_continuousWithinAt hFL hTS hIt hq
  obtain ⟨hτpos, -, hRq, -⟩ := hTS.first_return q hq
  have hmem : Ici (0 : ℝ) ×ˢ (univ : Set E3) ∈ 𝓝 (sd.τ q, q) :=
    prod_mem_nhds (Ici_mem_nhds hτpos) univ_mem
  have h1 : Tendsto (fun w => φ (sd.τ w) w) (𝓝[sd.Nall \ sd.Γ φ] q) (𝓝 (sd.R q)) := by
    rw [hRq]
    exact (hFL.flow_cont.continuousAt hmem).tendsto.comp
      (hτ.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds))
  exact h1.congr' (eventually_nhdsWithin_of_forall fun w hw =>
    ((hTS.first_return w hw).2.2.1).symm)

end LorenzMap
