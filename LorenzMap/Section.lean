/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Closure of the images and preimages in `Λ`, for a return map on a compact set

Lemma 12.4 and Lemma 12.5, for an abstract return map. Everything here is proved;
the hypotheses are those stated. `N` is compact, `R : N ∖ Γ → N`,
`Rm m = R^m(N_m)`, `N_m = N ∖ ⋃_{i<m} R^{-i}Γ`, and `Λ = ⋂_m Rm m`. `H ⊆ N` is a set with
`R(H ∖ Γ) ⊆ H` containing `t⁻, t⁺` (in the application, the set `𝓗` of hits of `W^u(0)`), and the
point form of the cusp limit (Proposition 12.3) says that limit points of `R(x_k)`,
`x_k → x ∈ Γ`, are `t⁻` or `t⁺`.
-/

open Set Filter Topology

namespace LorenzMap

variable {α : Type*}

/-- `Rm N Γ R m = R^m(N ∖ ⋃_{i<m} R^{-i}Γ)`, defined recursively. -/
def Rm (N Γ : Set α) (R : α → α) : ℕ → Set α
  | 0 => N
  | m + 1 => R '' (Rm N Γ R m \ Γ)

variable {N Γ H : Set α} {R : α → α} {tm tp : α}

/-- **Lemma 12.4, second assertion**: `R^{m+1}(N_{m+1}) ⊆ R^m(N_m)`. -/
lemma Rm_succ_sub (hRN : ∀ x ∈ N \ Γ, R x ∈ N) : ∀ m, Rm N Γ R (m + 1) ⊆ Rm N Γ R m := by
  intro m
  induction m with
  | zero => rintro _ ⟨x, hx, rfl⟩; exact hRN x hx
  | succ m ih =>
    rintro _ ⟨x, ⟨hx, hxΓ⟩, rfl⟩
    exact ⟨x, ⟨ih hx, hxΓ⟩, rfl⟩

lemma Rm_anti (hRN : ∀ x ∈ N \ Γ, R x ∈ N) : Antitone (Rm N Γ R) :=
  antitone_nat_of_succ_le (Rm_succ_sub hRN)

lemma Rm_sub (hRN : ∀ x ∈ N \ Γ, R x ∈ N) (m : ℕ) : Rm N Γ R m ⊆ N :=
  Rm_anti hRN (Nat.zero_le m)

/-- `R` maps `Λ ∖ Γ` into `Λ` (Lemma 12.1(d)). -/
lemma R_mem_Lam (hRN : ∀ x ∈ N \ Γ, R x ∈ N) {x : α} (hx : x ∈ ⋂ m, Rm N Γ R m) (hxΓ : x ∉ Γ) :
    R x ∈ ⋂ m, Rm N Γ R m := by
  rw [mem_iInter] at hx ⊢
  intro m
  exact Rm_succ_sub hRN m ⟨x, ⟨hx m, hxΓ⟩, rfl⟩

variable [MetricSpace α]

/-- **Lemma 12.4, first assertion**: `cl (Rm m) ⊆ Rm m ∪ H`. -/
lemma closure_Rm (hN : IsCompact N) (hRN : ∀ x ∈ N \ Γ, R x ∈ N)
    (hRc : ∀ x ∈ N \ Γ, ContinuousWithinAt R (N \ Γ) x)
    (hpf : ∀ (xs : ℕ → α) (x z : α), (∀ k, xs k ∈ N \ Γ) → Tendsto xs atTop (𝓝 x) → x ∈ Γ →
      MapClusterPt z atTop (R ∘ xs) → z = tm ∨ z = tp)
    (hH : ∀ x ∈ H \ Γ, R x ∈ H) (htm : tm ∈ H) (htp : tp ∈ H) :
    ∀ m, closure (Rm N Γ R m) ⊆ Rm N Γ R m ∪ H := by
  intro m
  induction m with
  | zero => exact fun z hz => Or.inl (hN.isClosed.closure_subset hz)
  | succ m ih =>
    intro z hz
    obtain ⟨zs, hzs, hzt⟩ := mem_closure_iff_seq_limit.1 hz
    choose xs hxs hRx using hzs
    obtain ⟨x, hxN, ψ, hψ, hxt⟩ := hN.tendsto_subseq fun k => Rm_sub hRN m (hxs k).1
    have hzψ : Tendsto (R ∘ (xs ∘ ψ)) atTop (𝓝 z) := by
      have : R ∘ (xs ∘ ψ) = zs ∘ ψ := funext fun k => hRx (ψ k)
      rw [this]
      exact hzt.comp hψ.tendsto_atTop
    have hxcl : x ∈ closure (Rm N Γ R m) :=
      mem_closure_of_tendsto hxt (Eventually.of_forall fun k => (hxs (ψ k)).1)
    have hxsN : ∀ k, (xs ∘ ψ) k ∈ N \ Γ := fun k =>
      ⟨Rm_sub hRN m (hxs (ψ k)).1, (hxs (ψ k)).2⟩
    by_cases hxΓ : x ∈ Γ
    · right
      rcases hpf _ x z hxsN hxt hxΓ hzψ.mapClusterPt with rfl | rfl
      · exact htm
      · exact htp
    · have hlim : Tendsto (R ∘ (xs ∘ ψ)) atTop (𝓝 (R x)) :=
        (hRc x ⟨hxN, hxΓ⟩).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hxt, Eventually.of_forall hxsN⟩)
      have hzx : z = R x := tendsto_nhds_unique hzψ hlim
      rcases ih hxcl with h | h
      · exact Or.inl ⟨x, ⟨h, hxΓ⟩, hzx.symm⟩
      · exact Or.inr (hzx ▸ hH x ⟨h, hxΓ⟩)

/-- **Lemma 12.5 (preimages in `Λ`).** Every `x ∈ Λ ∖ {t⁻, t⁺}` is `R(x′)` for some
`x′ ∈ Λ ∖ Γ`. -/
theorem Lam_preimage (hN : IsCompact N) (hRN : ∀ x ∈ N \ Γ, R x ∈ N)
    (hRc : ∀ x ∈ N \ Γ, ContinuousWithinAt R (N \ Γ) x)
    (hpf : ∀ (xs : ℕ → α) (x z : α), (∀ k, xs k ∈ N \ Γ) → Tendsto xs atTop (𝓝 x) → x ∈ Γ →
      MapClusterPt z atTop (R ∘ xs) → z = tm ∨ z = tp)
    (hH : ∀ x ∈ H \ Γ, R x ∈ H) (htm : tm ∈ H) (htp : tp ∈ H)
    (hHΛ : H ⊆ ⋂ m, Rm N Γ R m)
    {x : α} (hx : x ∈ ⋂ m, Rm N Γ R m) (hxm : x ≠ tm) (hxp : x ≠ tp) :
    ∃ x' ∈ (⋂ m, Rm N Γ R m) \ Γ, R x' = x := by
  have hx' : ∀ m, ∃ y, y ∈ Rm N Γ R m \ Γ ∧ R y = x := fun m => by
    have := mem_iInter.1 hx (m + 1)
    obtain ⟨y, hy, hyx⟩ := this
    exact ⟨y, hy, hyx⟩
  choose ys hys hRy using hx'
  obtain ⟨x', hx'N, ψ, hψ, hxt⟩ := hN.tendsto_subseq fun k => Rm_sub hRN k (hys k).1
  have hcl : ∀ k, x' ∈ Rm N Γ R k ∪ H := by
    intro k
    apply closure_Rm hN hRN hRc hpf hH htm htp k
    apply mem_closure_of_tendsto hxt
    filter_upwards [hψ.tendsto_atTop.eventually_ge_atTop k] with n hn
    exact Rm_anti hRN hn (hys (ψ n)).1
  have hx'Λ : x' ∈ ⋂ m, Rm N Γ R m := by
    by_cases hxH : x' ∈ H
    · exact hHΛ hxH
    · exact mem_iInter.2 fun k => (hcl k).resolve_right hxH
  have hconst : R ∘ (ys ∘ ψ) = fun _ => x := funext fun k => hRy (ψ k)
  have hysN : ∀ k, (ys ∘ ψ) k ∈ N \ Γ := fun k => ⟨Rm_sub hRN _ (hys (ψ k)).1, (hys (ψ k)).2⟩
  by_cases hΓ : x' ∈ Γ
  · exfalso
    have hcp : MapClusterPt x atTop (R ∘ (ys ∘ ψ)) := by
      rw [hconst]; exact tendsto_const_nhds.mapClusterPt
    rcases hpf _ x' x hysN hxt hΓ hcp with h | h
    · exact hxm h
    · exact hxp h
  · refine ⟨x', ⟨hx'Λ, hΓ⟩, ?_⟩
    have hlim : Tendsto (R ∘ (ys ∘ ψ)) atTop (𝓝 (R x')) :=
      (hRc x' ⟨hx'N, hΓ⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hxt, Eventually.of_forall hysN⟩)
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

end LorenzMap
