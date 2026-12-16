/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# One-dimensional lemmas for the leaf space

Facts about real functions of one variable (monotonicity from a non-vanishing derivative, images of
one-sided intervals, images of null sets, eventually periodic sequences) used in Section 16 on the leaf space. Proved in full; no hypotheses beyond those stated.
-/

open MeasureTheory Set Filter Topology Metric

namespace LorenzMap

/-- One-sided interval of length `ε` at `c`: `(c, c + ε)` (`true`) or `(c - ε, c)` (`false`). -/
def sideI (c ε : ℝ) : Bool → Set ℝ
  | true => Ioo c (c + ε)
  | false => Ioo (c - ε) c

lemma sideI_mono {c ε ε' : ℝ} (h : ε' ≤ ε) (b : Bool) : sideI c ε' b ⊆ sideI c ε b := by
  cases b
  · exact Ioo_subset_Ioo (by linarith) le_rfl
  · exact Ioo_subset_Ioo le_rfl (by linarith)

lemma sideI_subset_ball {c ε : ℝ} (b : Bool) : sideI c ε b ⊆ ball c ε := by
  intro u hu
  rw [Real.ball_eq_Ioo]
  cases b <;> simp only [sideI, mem_Ioo] at hu <;> constructor <;> linarith [hu.1, hu.2]

lemma sideI_volume_pos {c ε : ℝ} (hε : 0 < ε) (b : Bool) : 0 < volume (sideI c ε b) := by
  cases b <;> simp [sideI, Real.volume_Ioo, hε]

/-- A function with nonzero derivative on a convex set is strictly monotone or strictly
antitone there (Darboux). -/
lemma strictMono_or_anti {f d : ℝ → ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (hd : ∀ u ∈ S, HasDerivAt f (d u) u ∧ d u ≠ 0) : StrictMonoOn f S ∨ StrictAntiOn f S := by
  have hcont : ContinuousOn f S := fun u hu => (hd u hu).1.continuousAt.continuousWithinAt
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne hS
      (fun u hu => (hd u hu).1.hasDerivWithinAt) (fun u hu => (hd u hu).2) with h | h
  · right
    exact strictAntiOn_of_deriv_neg hS hcont fun u hu => by
      rw [(hd u (interior_subset hu)).1.deriv]; exact h u (interior_subset hu)
  · left
    exact strictMonoOn_of_deriv_pos hS hcont fun u hu => by
      rw [(hd u (interior_subset hu)).1.deriv]; exact h u (interior_subset hu)

/-- A strictly monotone or antitone function, continuous on `[c - ε, c + ε]`, maps each one-sided
interval at `c` onto a set containing a one-sided interval at `f c`. -/
lemma image_sideI {f : ℝ → ℝ} {c ε : ℝ} (hε : 0 < ε) (hc : ContinuousOn f (Icc (c - ε) (c + ε)))
    (hm : StrictMonoOn f (Icc (c - ε) (c + ε)) ∨ StrictAntiOn f (Icc (c - ε) (c + ε)))
    (b : Bool) : ∃ ε' > 0, ∃ b' : Bool, sideI (f c) ε' b' ⊆ f '' sideI c ε b := by
  have hcm : c ∈ Icc (c - ε) (c + ε) := ⟨by linarith, by linarith⟩
  have hl : c - ε ∈ Icc (c - ε) (c + ε) := ⟨le_rfl, by linarith⟩
  have hr : c + ε ∈ Icc (c - ε) (c + ε) := ⟨by linarith, le_rfl⟩
  have hc1 : ContinuousOn f (Icc c (c + ε)) := hc.mono (Icc_subset_Icc (by linarith) le_rfl)
  have hc2 : ContinuousOn f (Icc (c - ε) c) := hc.mono (Icc_subset_Icc le_rfl (by linarith))
  rcases hm with hm | hm <;> cases b
  · refine ⟨f c - f (c - ε), sub_pos.2 (hm hl hcm (by linarith)), false, ?_⟩
    simp only [sideI, sub_sub_cancel]
    exact intermediate_value_Ioo (by linarith) hc2
  · refine ⟨f (c + ε) - f c, sub_pos.2 (hm hcm hr (by linarith)), true, ?_⟩
    simp only [sideI, add_sub_cancel]
    exact intermediate_value_Ioo (by linarith) hc1
  · refine ⟨f (c - ε) - f c, sub_pos.2 (hm hl hcm (by linarith)), true, ?_⟩
    simp only [sideI, add_sub_cancel]
    exact intermediate_value_Ioo' (by linarith) hc2
  · refine ⟨f c - f (c + ε), sub_pos.2 (hm hcm hr (by linarith)), false, ?_⟩
    simp only [sideI, sub_sub_cancel]
    exact intermediate_value_Ioo' (by linarith) hc1

/-- The image of a Lebesgue-null set under a map differentiable on it is null. -/
lemma volume_image_null {f d : ℝ → ℝ} {A : Set ℝ} (hd : ∀ u ∈ A, HasDerivAt f (d u) u)
    (hA : volume A = 0) : volume (f '' A) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt) hA

/-- Transfer of an almost-everywhere property through a differentiable map: if `T ⊆ f '' S`,
every good point of `S` is mapped to a good point, and the bad points of `S` are null, then the
bad points of `T` are null. -/
lemma null_bad_image {f d : ℝ → ℝ} {S T : Set ℝ} {P Q : ℝ → Prop}
    (hd : ∀ u ∈ S, HasDerivAt f (d u) u) (hT : T ⊆ f '' S) (hPQ : ∀ u ∈ S, P u → Q (f u))
    (hS : volume {u ∈ S | ¬ P u} = 0) : volume {v ∈ T | ¬ Q v} = 0 := by
  apply measure_mono_null _ (volume_image_null (fun u hu => hd u hu.1) hS)
  rintro v ⟨hvT, hvQ⟩
  obtain ⟨u, hu, rfl⟩ := hT hvT
  exact ⟨u, ⟨hu, fun hP => hvQ (hPQ u hu hP)⟩, rfl⟩

/-- A strictly monotone or antitone function, continuous on `[c - a, c + a]`, maps `(c - a, c + a)`
onto a neighbourhood of `f c`. -/
lemma image_nhds {f : ℝ → ℝ} {c a : ℝ} (ha : 0 < a) (hc : ContinuousOn f (Icc (c - a) (c + a)))
    (hm : StrictMonoOn f (Icc (c - a) (c + a)) ∨ StrictAntiOn f (Icc (c - a) (c + a))) :
    ∃ W' ∈ 𝓝 (f c), W' ⊆ f '' Ioo (c - a) (c + a) := by
  have hcm : c ∈ Icc (c - a) (c + a) := ⟨by linarith, by linarith⟩
  have hl : c - a ∈ Icc (c - a) (c + a) := ⟨le_rfl, by linarith⟩
  have hr : c + a ∈ Icc (c - a) (c + a) := ⟨by linarith, le_rfl⟩
  rcases hm with hm | hm
  · exact ⟨_, Ioo_mem_nhds (hm hl hcm (by linarith)) (hm hcm hr (by linarith)),
      intermediate_value_Ioo (by linarith) hc⟩
  · exact ⟨_, Ioo_mem_nhds (hm hcm hr (by linarith)) (hm hl hcm (by linarith)),
      intermediate_value_Ioo' (by linarith) hc⟩

/-- Image of a one-sided interval `(z, z + δ)` under a strictly monotone or antitone continuous
map with limit `L` at `z⁺`: it contains a one-sided interval at `L`. -/
lemma cusp_image {f : ℝ → ℝ} {z δ L : ℝ} (hδ : 0 < δ) (hc : ContinuousOn f (Ioo z (z + δ)))
    (hm : StrictMonoOn f (Ioo z (z + δ)) ∨ StrictAntiOn f (Ioo z (z + δ)))
    (hL : Tendsto f (𝓝[>] z) (𝓝 L)) :
    ∃ ε > 0, ∃ b : Bool, sideI L ε b ⊆ f '' Ioo z (z + δ) := by
  have hm_mem : z + δ / 2 ∈ Ioo z (z + δ) := ⟨by linarith, by linarith⟩
  have ha_mem : z + δ / 4 ∈ Ioo z (z + δ) := ⟨by linarith, by linarith⟩
  have hev : ∀ᶠ u in 𝓝[>] z, u ∈ Ioo z (z + δ / 4) := Ioo_mem_nhdsGT (by linarith)
  have hsub : ∀ a ∈ Ioo z (z + δ / 4), Icc a (z + δ / 2) ⊆ Ioo z (z + δ) := fun a ha u hu =>
    ⟨by linarith [ha.1, hu.1], by linarith [hu.2]⟩
  rcases hm with hm | hm
  · have hLa : L ≤ f (z + δ / 4) := le_of_tendsto hL (hev.mono fun u hu =>
      (hm ⟨hu.1, by linarith [hu.2]⟩ ha_mem hu.2).le)
    have hfa : f (z + δ / 4) < f (z + δ / 2) := hm ha_mem hm_mem (by linarith)
    refine ⟨f (z + δ / 2) - L, by linarith, true, ?_⟩
    intro v hv
    simp only [sideI, add_sub_cancel] at hv
    obtain ⟨a, ha1, ha2⟩ := ((hL.eventually (gt_mem_nhds hv.1)).and hev).exists
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Ioo (by linarith [ha2.2]) (hc.mono (hsub a ha2))
      ⟨ha1, hv.2⟩
    exact ⟨u, ⟨by linarith [hu.1, ha2.1], by linarith [hu.2]⟩, rfl⟩
  · have hLa : f (z + δ / 4) ≤ L := ge_of_tendsto hL (hev.mono fun u hu =>
      (hm ⟨hu.1, by linarith [hu.2]⟩ ha_mem hu.2).le)
    have hfa : f (z + δ / 2) < f (z + δ / 4) := hm ha_mem hm_mem (by linarith)
    refine ⟨L - f (z + δ / 2), by linarith, false, ?_⟩
    intro v hv
    simp only [sideI, sub_sub_cancel] at hv
    obtain ⟨a, ha1, ha2⟩ := ((hL.eventually (lt_mem_nhds hv.2)).and hev).exists
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Ioo' (by linarith [ha2.2]) (hc.mono (hsub a ha2))
      ⟨hv.1, ha1⟩
    exact ⟨u, ⟨by linarith [hu.1, ha2.1], by linarith [hu.2]⟩, rfl⟩

/-- Image of a one-sided interval `(z - δ, z)` under a strictly monotone or antitone continuous
map with limit `L` at `z⁻`: it contains a one-sided interval at `L`. -/
lemma cusp_image_left {f : ℝ → ℝ} {z δ L : ℝ} (hδ : 0 < δ) (hc : ContinuousOn f (Ioo (z - δ) z))
    (hm : StrictMonoOn f (Ioo (z - δ) z) ∨ StrictAntiOn f (Ioo (z - δ) z))
    (hL : Tendsto f (𝓝[<] z) (𝓝 L)) :
    ∃ ε > 0, ∃ b : Bool, sideI L ε b ⊆ f '' Ioo (z - δ) z := by
  have hm_mem : z - δ / 2 ∈ Ioo (z - δ) z := ⟨by linarith, by linarith⟩
  have ha_mem : z - δ / 4 ∈ Ioo (z - δ) z := ⟨by linarith, by linarith⟩
  have hev : ∀ᶠ u in 𝓝[<] z, u ∈ Ioo (z - δ / 4) z := Ioo_mem_nhdsLT (by linarith)
  have hsub : ∀ a ∈ Ioo (z - δ / 4) z, Icc (z - δ / 2) a ⊆ Ioo (z - δ) z := fun a ha u hu =>
    ⟨by linarith [hu.1], by linarith [ha.2, hu.2]⟩
  rcases hm with hm | hm
  · have hLa : f (z - δ / 4) ≤ L := ge_of_tendsto hL (hev.mono fun u hu =>
      (hm ha_mem ⟨by linarith [hu.1], hu.2⟩ hu.1).le)
    have hfa : f (z - δ / 2) < f (z - δ / 4) := hm hm_mem ha_mem (by linarith)
    refine ⟨L - f (z - δ / 2), by linarith, false, ?_⟩
    intro v hv
    simp only [sideI, sub_sub_cancel] at hv
    obtain ⟨a, ha1, ha2⟩ := ((hL.eventually (lt_mem_nhds hv.2)).and hev).exists
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Ioo (by linarith [ha2.1]) (hc.mono (hsub a ha2))
      ⟨hv.1, ha1⟩
    exact ⟨u, ⟨by linarith [hu.1], by linarith [hu.2, ha2.2]⟩, rfl⟩
  · have hLa : L ≤ f (z - δ / 4) := le_of_tendsto hL (hev.mono fun u hu =>
      (hm ha_mem ⟨by linarith [hu.1], hu.2⟩ hu.1).le)
    have hfa : f (z - δ / 4) < f (z - δ / 2) := hm hm_mem ha_mem (by linarith)
    refine ⟨f (z - δ / 2) - L, by linarith, true, ?_⟩
    intro v hv
    simp only [sideI, add_sub_cancel] at hv
    obtain ⟨a, ha1, ha2⟩ := ((hL.eventually (gt_mem_nhds hv.1)).and hev).exists
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Ioo' (by linarith [ha2.1]) (hc.mono (hsub a ha2))
      ⟨ha1, hv.2⟩
    exact ⟨u, ⟨by linarith [hu.1], by linarith [hu.2, ha2.2]⟩, rfl⟩

/-- One-sided intervals are convex. -/
lemma convex_sideI (c ε : ℝ) (b : Bool) : Convex ℝ (sideI c ε b) := by
  cases b <;> exact convex_Ioo _ _

/-- Iterating `ℓ (k + 1) = G (ℓ k)` from a repeated value: the sequence is periodic from `i` on. -/
lemma periodic_of_repeat {α : Type*} (G : α → α) (ℓ : ℕ → α) (N : ℕ)
    (hstep : ∀ k, 1 ≤ k → k < N → ℓ (k + 1) = G (ℓ k)) {i p : ℕ} (hi : 1 ≤ i) (hp : 0 < p)
    (hip : i + p ≤ N) (heq : ℓ (i + p) = ℓ i) :
    ∀ m, i ≤ m → m ≤ N → ℓ m = ℓ (i + (m - i) % p) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    intro hmN
    have hr : (m - i) % p < p := Nat.mod_lt _ hp
    rw [hstep m (by omega) (by omega), ih (by omega)]
    have hdec : m + 1 - i = ((m - i) % p + 1) + p * ((m - i) / p) := by
      have := Nat.mod_add_div (m - i) p; omega
    rw [hdec, Nat.add_mul_mod_self_left]
    rcases Nat.lt_or_ge ((m - i) % p + 1) p with h | h
    · rw [Nat.mod_eq_of_lt h, ← add_assoc]
      exact (hstep _ (by omega) (by omega)).symm
    · have hpe : (m - i) % p + 1 = p := by omega
      rw [hpe, Nat.mod_self, add_zero, ← heq]
      have hip' : i + p = i + (m - i) % p + 1 := by omega
      rw [hip']
      exact (hstep _ (by omega) (by omega)).symm

end LorenzMap
