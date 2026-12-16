/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LorenzMap.Hypotheses

/-!
# The leaf space of `N*`, and the contradiction of Section 16

Proved here, from the attracting set of `SingularHyperbolic`, `TuckerSection`, `Itinerary`,
`StatementD`, the conclusions of the leaf-space proposition (`LeafSpaceConclusions`), continuity
of `R`, the point form of the cusp limit, eventual expansion (`LeafMap.Expanding`) and the
function `ψ` (`PsiData`):
* Lemma 12.2: `W^u(0) ⊂ Λ`, the hits lie in `Λ`, `h_k ∉ Γ` for `k < 27`, and
  `ℓ(h_{k+1}) = g(ℓ(h_k))`;
* `g` is `C¹` on `J` and maps `J` to `J` (`good`);
* the leaves meeting `Λ` are forward invariant (`Lset_fwd`), lie in the closure of every
  forward-invariant open set of leaves that meets them (`Lset_dense`, from transitivity, as in
  Lemma 15.7(c)), and every leaf other than `c₀, c₀′` has a regular `Λ`-preimage
  (`Lset_pre`, Lemma 12.5);
* `c₁, …, c₂₅` are pairwise distinct (Theorem 15.8, last assertion, from
  `h₂₇ ∈ N_R`), and (D) holds at `j = 9, 10, 11` (proof of Proposition 15.11, from Computation 2.9);
* Lemma 16.6: `J_b` is open, inside `J`, and carried forward by `g` (`Jb_forward`);
* (L1) and (L2) for `𝒪 = J_b` (`LeafMap.L1`, `LeafMap.L2`); the blow-up of `ψ` at `c₀` from
  `0_Z ∈ J_b`, transported to `c_j ∈ J_b`; the contradiction (`false_of_psiData`);
* Proposition 5.1 (`transversality`).
-/

open MeasureTheory Filter Topology Set Metric

noncomputable section

namespace LorenzMap

variable {φ : ℝ → E3 → E3} {Λ : Set E3} {sd : SecData} {ld : LeafData}

@[simp] lemma toMap_zero (ld : LeafData) : ld.toMap.zero = ld.zero := rfl
@[simp] lemma toMap_gc (ld : LeafData) : ld.toMap.gc = ld.gc := rfl
@[simp] lemma toMap_gf (ld : LeafData) : ld.toMap.gf = ld.gf := rfl
@[simp] lemma toMap_gd (ld : LeafData) : ld.toMap.gd = ld.gd := rfl
lemma toMap_J (ld : LeafData) : ld.toMap.J = Icc xa xb := rfl

lemma symS_zero : symS 0 = 0 := by ext i; fin_cases i <;> simp [symS]

lemma continuous_symS : Continuous symS := by unfold symS; fun_prop

lemma NL_eq (sd : SecData) : sd.N Comp.L = symS '' sd.N Comp.R := rfl

/-! ## Tucker's section -/

lemma Nall_compact (hIt : Itinerary φ sd) : IsCompact sd.Nall := by
  obtain ⟨e⟩ := hIt.NR_disc
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hR : IsCompact (sd.N Comp.R) := isCompact_iff_compactSpace.2 e.symm.compactSpace
  exact hR.union (by rw [NL_eq]; exact hR.image continuous_symS)

lemma N_disjoint (hIt : Itinerary φ sd) {p : E3} (hR : p ∈ sd.N Comp.R) (hL : p ∈ sd.N Comp.L) :
    False := by
  linarith [hIt.NR_side p hR, hIt.NL_side p hL]

lemma Nst_sub (sd : SecData) (X : Comp) : Nst sd X ⊆ sd.N X := fun _ hp => hp.1

lemma Nst_disjoint (hIt : Itinerary φ sd) {p : E3} (hR : p ∈ Nst sd Comp.R)
    (hL : p ∈ Nst sd Comp.L) : False := N_disjoint hIt hR.1 hL.1

/-- A point of `W^u(0)`, as an orbit tending to `0` backward, lies in the attracting set. -/
lemma orbit_mem_Λ (hSH : SingularHyperbolic φ Λ) {γ : ℝ → E3} (horb : ∀ s, ∀ t ≥ (0 : ℝ), φ t (γ s) = γ (s + t))
    (h0 : Tendsto γ atBot (𝓝 0)) (s : ℝ) : γ s ∈ Λ := by
  obtain ⟨U', hU'o, hΛU', hfwd, hΛeq⟩ := hSH.attracting
  have hU'0 : U' ∈ 𝓝 (0 : E3) := hU'o.mem_nhds (hΛU' hSH.zero_mem)
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atBot.1 (h0 hU'0)
  rw [hΛeq, mem_iInter₂]
  intro t ht
  set s' := min s₀ (s - t)
  have h1 : γ s' ∈ U' := hs₀ s' (min_le_left _ _)
  have hd : 0 ≤ s - t - s' := by have := min_le_right s₀ (s - t); linarith
  have h2 : γ (s - t) ∈ U' := by
    have := hfwd (s - t - s') hd (mem_image_of_mem _ h1)
    rwa [horb _ _ hd, show s' + (s - t - s') = s - t by ring] at this
  refine ⟨γ (s - t), h2, ?_⟩
  rw [horb _ _ ht, sub_add_cancel]

/-- **Lemma 12.2(a)**: `W^u(0) ⊂ Λ`, the branch `γu` (the other branch is
`unstable_sym_mem_Λ`). -/
lemma unstable_mem_Λ (hSH : SingularHyperbolic φ Λ) (hIt : Itinerary φ sd) (s : ℝ) : sd.γu s ∈ Λ :=
  orbit_mem_Λ hSH hIt.orbit hIt.to_zero s

lemma unstable_sym_mem_Λ (hSH : SingularHyperbolic φ Λ) (hTS : TuckerSection φ Λ sd) (hIt : Itinerary φ sd) (s : ℝ) :
    symS (sd.γu s) ∈ Λ := by
  refine orbit_mem_Λ hSH (γ := fun s => symS (sd.γu s)) (fun s t ht => ?_) ?_ s
  · rw [hTS.sym_comm t ht, hIt.orbit s t ht]
  · have := (continuous_symS.tendsto 0).comp hIt.to_zero
    rwa [symS_zero] at this

lemma downCross_hit (hIt : Itinerary φ sd) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    DownCross φ (sd.γu (sd.th k)) s ↔ CurveDownCross sd.γu (sd.th k + s) := by
  simp only [DownCross, CurveDownCross, hIt.orbit _ s hs]

/-- The hits lie in Tucker's `Λ = ⋂ Rⁿ N` (Lemma 12.2(c)). -/
lemma hit_mem_Lam (hSH : SingularHyperbolic φ Λ) (hTS : TuckerSection φ Λ sd) (hIt : Itinerary φ sd) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ 27) : sd.γu (sd.th k) ∈ sd.Lam φ := by
  rw [hTS.Lam_eq]
  exact ⟨unstable_mem_Λ hSH hIt _, hIt.hits_mem k hk1 hk⟩

/-- A hit with a successor is not in `Γ` (Lemma 12.2(c)). -/
lemma hit_not_Γ (hIt : Itinerary φ sd) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < 27) :
    sd.γu (sd.th k) ∉ sd.Γ φ := by
  obtain ⟨hlt, _⟩ := hIt.succ k hk1 hk
  have hΔ0 : 0 < sd.th (k + 1) - sd.th k := by linarith
  intro hΓ
  apply hΓ.2.1 _ hΔ0
  rw [downCross_hit hIt k hΔ0.le, add_sub_cancel]
  exact hIt.hit (k + 1) (by omega) (by omega)

lemma tm_mem_NR (hIt : Itinerary φ sd) : sd.tm ∈ sd.N Comp.R := by
  rcases hIt.hits_mem 1 le_rfl (by omega) with h | h
  · exact h
  · exfalso; linarith [hIt.NL_side _ h, hIt.h1]

/-- The set `𝓗` of Lemma 12.4: the points of both branches of `W^u(0)` in `N`. -/
def Hset (sd : SecData) : Set E3 := sd.Nall ∩ (range sd.γu ∪ symS '' range sd.γu)

lemma Hset_R (hTS : TuckerSection φ Λ sd) (hIt : Itinerary φ sd) : ∀ x ∈ Hset sd \ sd.Γ φ, sd.R x ∈ Hset sd := by
  rintro x ⟨⟨hxN, hx⟩, hxΓ⟩
  obtain ⟨hτ, _, hRx, _⟩ := hTS.first_return x ⟨hxN, hxΓ⟩
  refine ⟨hTS.R_maps x ⟨hxN, hxΓ⟩, ?_⟩
  rcases hx with ⟨s, rfl⟩ | ⟨_, ⟨s, rfl⟩, rfl⟩
  · left
    rw [hRx, hIt.orbit s _ hτ.le]
    exact mem_range_self _
  · right
    rw [hRx, hTS.sym_comm _ hτ.le, hIt.orbit s _ hτ.le]
    exact mem_image_of_mem _ (mem_range_self _)

lemma Hset_sub_Lam (hSH : SingularHyperbolic φ Λ) (hTS : TuckerSection φ Λ sd) (hIt : Itinerary φ sd) :
    Hset sd ⊆ sd.Lam φ := by
  rintro x ⟨hxN, hx⟩
  rw [hTS.Lam_eq]
  refine ⟨?_, hxN⟩
  rcases hx with ⟨s, rfl⟩ | ⟨_, ⟨s, rfl⟩, rfl⟩
  · exact unstable_mem_Λ hSH hIt s
  · exact unstable_sym_mem_Λ hSH hTS hIt s

lemma tm_mem_H (hIt : Itinerary φ sd) : sd.tm ∈ Hset sd :=
  ⟨Or.inl (tm_mem_NR hIt), Or.inl (mem_range_self _)⟩

lemma tp_mem_H (hIt : Itinerary φ sd) : symS sd.tm ∈ Hset sd :=
  ⟨Or.inr (mem_image_of_mem _ (tm_mem_NR hIt)), Or.inr (mem_image_of_mem _ (mem_range_self _))⟩

/-- **Lemma 12.5** for Tucker's section: every `x ∈ Λ ∖ {t⁻, t⁺}` is `R(x′)`,
`x′ ∈ Λ ∖ Γ`. -/
lemma Lam_preimage_section (hSH : SingularHyperbolic φ Λ) (hTS : TuckerSection φ Λ sd) (hIt : Itinerary φ sd)
    (hRc : ∀ x ∈ sd.Nall \ sd.Γ φ, ContinuousWithinAt sd.R (sd.Nall \ sd.Γ φ) x)
    (hpf : ∀ (xs : ℕ → E3) (x z : E3), (∀ k, xs k ∈ sd.Nall \ sd.Γ φ) →
      Tendsto xs atTop (𝓝 x) → x ∈ sd.Γ φ → MapClusterPt z atTop (sd.R ∘ xs) →
        z = sd.tm ∨ z = symS sd.tm)
    {x : E3} (hx : x ∈ sd.Lam φ) (hxm : x ≠ sd.tm) (hxp : x ≠ symS sd.tm) :
    ∃ x' ∈ sd.Lam φ \ sd.Γ φ, sd.R x' = x :=
  Lam_preimage (Nall_compact hIt) hTS.R_maps hRc hpf (Hset_R hTS hIt) (tm_mem_H hIt)
    (tp_mem_H hIt) (Hset_sub_Lam hSH hTS hIt) hx hxm hxp

/-! ## The leaf projection `ℓ` -/

open Classical in
/-- The leaf projection `ℓ : N* → J`, `ℓ p = (X, coord p)` for `p ∈ N*_X`. -/
def ell (sd : SecData) (ld : LeafData) (p : E3) : Comp × ℝ :=
  (if p ∈ Nst sd Comp.R then Comp.R else Comp.L, ld.coord p)

lemma ell_of_mem (hIt : Itinerary φ sd) {X : Comp} {p : E3} (hp : p ∈ Nst sd X) :
    ell sd ld p = (X, ld.coord p) := by
  cases X
  · simp [ell, hp]
  · have : p ∉ Nst sd Comp.R := fun h => Nst_disjoint hIt h hp
    simp [ell, this]

/-- The other component. -/
def Comp.swap : Comp → Comp
  | Comp.R => Comp.L
  | Comp.L => Comp.R

lemma Nst_swap_disjoint (hIt : Itinerary φ sd) {X : Comp} {p : E3} (h1 : p ∈ Nst sd X)
    (h2 : p ∈ Nst sd X.swap) : False := by
  cases X
  · exact Nst_disjoint hIt h1 h2
  · exact Nst_disjoint hIt h2 h1

lemma Nst_or_swap (hLSC : LeafSpaceConclusions φ Λ sd ld) {p : E3} (hp : p ∈ sd.Lam φ)
    (X : Comp) : p ∈ Nst sd X ∨ p ∈ Nst sd X.swap := by
  rcases hLSC.Lam_sub hp with h | h <;> cases X
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr h
  · exact Or.inl h

lemma good (hLSC : LeafSpaceConclusions φ Λ sd ld) : ld.toMap.Good where
  maps := fun X y hy hz => by
    rw [toMap_J] at hy ⊢
    rw [← hLSC.J_image X] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    have hpΓ : p ∉ sd.Γ φ := fun h => hz ((hLSC.Γ_eq X p hp).1 h)
    obtain ⟨hR, hc⟩ := hLSC.R_maps X p hp hpΓ
    simp only [toMap_gf]
    rw [← hc]
    exact (hLSC.coord_mem _ _ hR).1
  C1 := fun X y hy hz => hLSC.g_C1 X y hy hz

/-- For `x ∈ Λ`: `ℓ(x)` is regular iff `x ∉ Γ`, and then `ℓ(R x) = g(ℓ x)`. -/
lemma ell_R (hIt : Itinerary φ sd) (hLSC : LeafSpaceConclusions φ Λ sd ld) {x : E3}
    (hx : x ∈ sd.Lam φ) :
    (ld.toMap.Reg (ell sd ld x) ↔ x ∉ sd.Γ φ) ∧
      (x ∉ sd.Γ φ → ell sd ld (sd.R x) = ld.toMap.g (ell sd ld x)) := by
  have key : ∀ X, x ∈ Nst sd X → (ld.toMap.Reg (ell sd ld x) ↔ x ∉ sd.Γ φ) ∧
      (x ∉ sd.Γ φ → ell sd ld (sd.R x) = ld.toMap.g (ell sd ld x)) := by
    intro X hX
    rw [ell_of_mem hIt hX]
    refine ⟨?_, fun hxΓ => ?_⟩
    · simp only [LeafMap.Reg, toMap_zero]
      rw [hLSC.Γ_eq X x hX]
    · obtain ⟨hRN, hRc⟩ := hLSC.R_maps X x hX hxΓ
      rw [ell_of_mem hIt hRN, hRc]
      rfl
  rcases hLSC.Lam_sub hx with h | h
  · exact key _ h
  · exact key _ h

/-- Iterates of `R` on `Λ` and of `g` on leaves. -/
lemma ell_iter (hTS : TuckerSection φ Λ sd) (hIt : Itinerary φ sd) (hLSC : LeafSpaceConclusions φ Λ sd ld)
    {x : E3} (hx : x ∈ sd.Lam φ) :
    ∀ n, (∀ k < n, sd.R^[k] x ∉ sd.Γ φ) →
      sd.R^[n] x ∈ sd.Lam φ ∧ ell sd ld (sd.R^[n] x) = ld.toMap.g^[n] (ell sd ld x) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨hx, rfl⟩
  | succ n ih =>
    intro hΓ
    obtain ⟨hL, he⟩ := ih fun k hk => hΓ k (by omega)
    have hnΓ := hΓ n (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← he]
    exact ⟨R_mem_Lam hTS.R_maps hL hnΓ, (ell_R hIt hLSC hL).2 hnΓ⟩

/-- The leaves meeting `Λ`: `ℓ(Λ)`. -/
def Lset (φ : ℝ → E3 → E3) (sd : SecData) (ld : LeafData) : Set (Comp × ℝ) :=
  ell sd ld '' sd.Lam φ

lemma Lset_fwd (hTS : TuckerSection φ Λ sd) (hIt : Itinerary φ sd) (hLSC : LeafSpaceConclusions φ Λ sd ld) :
    ∀ q ∈ Lset φ sd ld, ld.toMap.Reg q → ld.toMap.g q ∈ Lset φ sd ld := by
  rintro _ ⟨x, hx, rfl⟩ hr
  have hxΓ := (ell_R hIt hLSC hx).1.1 hr
  exact ⟨sd.R x, R_mem_Lam hTS.R_maps hx hxΓ, (ell_R hIt hLSC hx).2 hxΓ⟩

/-- **The density step of Lemma 15.7(c)**: transitivity of `R` on `Λ` and continuity of
`ℓ` put every leaf meeting `Λ` in the closure of any forward-invariant open set of leaves meeting
one. -/
lemma Lset_dense (hTS : TuckerSection φ Λ sd) (hIt : Itinerary φ sd) (hLSC : LeafSpaceConclusions φ Λ sd ld)
    (U : Comp → Set ℝ) (hU : ld.toMap.FwdOpen U)
    (hmeet : ∃ q ∈ Lset φ sd ld, q.2 ∈ U q.1) :
    ∀ q ∈ Lset φ sd ld, q.2 ∈ closure (U q.1) := by
  have hopenZ : ∀ Z, ∃ UZ : Set E3, IsOpen UZ ∧ ld.coord ⁻¹' (U Z) ∩ Nst sd Z = UZ ∩ Nst sd Z :=
    fun Z => continuousOn_iff'.1 (hLSC.coord_cont Z) _ (hU.isOpen Z)
  choose UZ hUZo hUZ using hopenZ
  set U' := (UZ Comp.R ∩ (Nst sd Comp.L)ᶜ) ∪ (UZ Comp.L ∩ (Nst sd Comp.R)ᶜ) with hU'def
  have hU'o : IsOpen U' := ((hUZo _).inter (hLSC.Nst_closed _).isOpen_compl).union
    ((hUZo _).inter (hLSC.Nst_closed _).isOpen_compl)
  have hU'iff : ∀ x ∈ sd.Lam φ, x ∈ U' ↔ (ell sd ld x).2 ∈ U (ell sd ld x).1 := by
    intro x hx
    rcases hLSC.Lam_sub hx with hX | hX
    · have hnL : x ∉ Nst sd Comp.L := fun h => Nst_disjoint hIt hX h
      have := Set.ext_iff.1 (hUZ Comp.R) x
      simp only [mem_inter_iff, mem_preimage, hX, and_true] at this
      rw [ell_of_mem hIt hX]
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact this.2 h1
        · exact absurd hX h2
      · intro h; exact Or.inl ⟨this.1 h, hnL⟩
    · have hnR : x ∉ Nst sd Comp.R := fun h => Nst_disjoint hIt h hX
      have := Set.ext_iff.1 (hUZ Comp.L) x
      simp only [mem_inter_iff, mem_preimage, hX, and_true] at this
      rw [ell_of_mem hIt hX]
      constructor
      · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · exact absurd hX h2
        · exact this.2 h1
      · intro h; exact Or.inr ⟨this.1 h, hnR⟩
  rintro _ ⟨x, hx, rfl⟩
  by_contra hcl
  obtain ⟨X, hX⟩ : ∃ X, x ∈ Nst sd X := by
    rcases hLSC.Lam_sub hx with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  rw [ell_of_mem hIt hX] at hcl
  have hW : (closure (U X))ᶜ ∈ 𝓝 (ld.coord x) := isClosed_closure.isOpen_compl.mem_nhds hcl
  obtain ⟨V, hVo, hxV, hVsub⟩ := mem_nhdsWithin.1 (hLSC.coord_cont X x hX hW)
  set V' := V ∩ (Nst sd X.swap)ᶜ
  have hV'o : IsOpen V' := hVo.inter (hLSC.Nst_closed _).isOpen_compl
  have hxV' : x ∈ V' := ⟨hxV, fun h => Nst_swap_disjoint hIt hX h⟩
  obtain ⟨q₀, ⟨x₀, hx₀, rfl⟩, hq₀⟩ := hmeet
  obtain ⟨n, x₁, ⟨hx₁U, hx₁L⟩, hnΓ, hRn⟩ := hTS.transitive U' V' hU'o hV'o
    ⟨x₀, (hU'iff x₀ hx₀).2 hq₀, hx₀⟩ ⟨x, hxV', hx⟩
  obtain ⟨hnL, hne⟩ := ell_iter hTS hIt hLSC hx₁L n hnΓ
  -- `g^k (ℓ x₁)` stays in `U`
  have hUk : ∀ k ≤ n, (ld.toMap.g^[k] (ell sd ld x₁)).2 ∈ U (ld.toMap.g^[k] (ell sd ld x₁)).1 := by
    intro k
    induction k with
    | zero => intro _; exact (hU'iff x₁ hx₁L).1 hx₁U
    | succ k ih =>
      intro hk
      obtain ⟨hkL, hke⟩ := ell_iter hTS hIt hLSC hx₁L k fun i hi => hnΓ i (by omega)
      have hreg : ld.toMap.Reg (ld.toMap.g^[k] (ell sd ld x₁)) := by
        rw [← hke]; exact (ell_R hIt hLSC hkL).1.2 (hnΓ k (by omega))
      rw [Function.iterate_succ_apply']
      exact hU.fwd _ (ih (by omega)) hreg
  have hRnX : sd.R^[n] x₁ ∈ Nst sd X :=
    (Nst_or_swap hLSC hnL X).resolve_right hRn.2
  have h1 := hUk n le_rfl
  rw [← hne, ell_of_mem hIt hRnX] at h1
  exact hVsub ⟨hRn.1, hRnX⟩ (subset_closure h1)

/-- **Lemma 12.5 on leaves**: every leaf meeting `Λ` other than `c₀ = ℓ(t⁻)`,
`c₀′ = ℓ(t⁺)` has a regular `Λ`-preimage. -/
lemma Lset_pre (hSH : SingularHyperbolic φ Λ) (hTS : TuckerSection φ Λ sd) (hIt : Itinerary φ sd)
    (hLSC : LeafSpaceConclusions φ Λ sd ld)
    (hRc : ∀ x ∈ sd.Nall \ sd.Γ φ, ContinuousWithinAt sd.R (sd.Nall \ sd.Γ φ) x)
    (hpf : ∀ (xs : ℕ → E3) (x z : E3), (∀ k, xs k ∈ sd.Nall \ sd.Γ φ) →
      Tendsto xs atTop (𝓝 x) → x ∈ sd.Γ φ → MapClusterPt z atTop (sd.R ∘ xs) →
        z = sd.tm ∨ z = symS sd.tm) :
    ∀ q ∈ Lset φ sd ld, q ≠ ell sd ld sd.tm → q ≠ ell sd ld (symS sd.tm) →
      ∃ q' ∈ Lset φ sd ld, ld.toMap.Reg q' ∧ ld.toMap.g q' = q := by
  rintro _ ⟨x, hx, rfl⟩ h1 h2
  obtain ⟨x', ⟨hx'L, hx'Γ⟩, hRx'⟩ := Lam_preimage_section hSH hTS hIt hRc hpf hx
    (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h]))
  refine ⟨ell sd ld x', ⟨x', hx'L, rfl⟩, (ell_R hIt hLSC hx'L).1.2 hx'Γ, ?_⟩
  rw [← (ell_R hIt hLSC hx'L).2 hx'Γ, hRx']

/-! ## The leaves of the hits -/

/-- `ℓ(h_k)` for `k = 1, …, 27`; `c_j = ℓ(h_{j+1})`. -/
def hleaf (sd : SecData) (ld : LeafData) (k : ℕ) : Comp × ℝ := ell sd ld (sd.γu (sd.th k))

/-- A point of `Λ` in `{y > x}` is in `N*_L`; in `{y < x}`, in `N*_R`. -/
lemma Nst_of_side (hIt : Itinerary φ sd) (hLSC : LeafSpaceConclusions φ Λ sd ld) {p : E3}
    (hp : p ∈ sd.Lam φ) : (p 0 < p 1 → p ∈ Nst sd Comp.L) ∧ (p 1 < p 0 → p ∈ Nst sd Comp.R) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases hLSC.Lam_sub hp with h' | h'
    · exfalso; linarith [hIt.NR_side p h'.1]
    · exact h'
  · rcases hLSC.Lam_sub hp with h' | h'
    · exact h'
    · exfalso; linarith [hIt.NL_side p h'.1]

lemma hleaf_step (hSH : SingularHyperbolic φ Λ) (hTS : TuckerSection φ Λ sd) (hIt : Itinerary φ sd)
    (hLSC : LeafSpaceConclusions φ Λ sd ld) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < 27) :
    ld.toMap.Reg (hleaf sd ld k) ∧ hleaf sd ld (k + 1) = ld.toMap.g (hleaf sd ld k) := by
  have hL := hit_mem_Lam hSH hTS hIt hk1 hk.le
  have hΓ := hit_not_Γ hIt hk1 hk
  refine ⟨(ell_R hIt hLSC hL).1.2 hΓ, ?_⟩
  simp only [hleaf]
  rw [← hIt.R_hits k hk1 hk]
  exact (ell_R hIt hLSC hL).2 hΓ

/-- `ℓ(h_{k+1}) = g^k(c₀)`, `c₀ = ℓ(t⁻)`, for `k ≤ 26`. -/
lemma hleaf_iter (hSH : SingularHyperbolic φ Λ) (hTS : TuckerSection φ Λ sd) (hIt : Itinerary φ sd)
    (hLSC : LeafSpaceConclusions φ Λ sd ld) :
    ∀ k ≤ 26, hleaf sd ld (k + 1) = ld.toMap.g^[k] (ell sd ld sd.tm) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ← ih (by omega)]
    exact (hleaf_step hSH hTS hIt hLSC (by omega) (by omega)).2

lemma hleaf_comp (hSH : SingularHyperbolic φ Λ) (hTS : TuckerSection φ Λ sd) (hIt : Itinerary φ sd)
    (hLSC : LeafSpaceConclusions φ Λ sd ld) :
    (∀ k, 2 ≤ k → k ≤ 26 → (hleaf sd ld k).1 = Comp.L) ∧ (hleaf sd ld 27).1 = Comp.R := by
  constructor
  · intro k hk2 hk
    have hp := (Nst_of_side hIt hLSC (hit_mem_Lam hSH hTS hIt (by omega) (by omega))).1
      (hIt.h2_26 k hk2 hk)
    simp only [hleaf]
    rw [ell_of_mem hIt hp]
  · have hp := (Nst_of_side hIt hLSC (hit_mem_Lam hSH hTS hIt (by omega) le_rfl)).2 hIt.h27
    simp only [hleaf]
    rw [ell_of_mem hIt hp]

/-- **Theorem 15.8, last assertion** (from `h₂₇ ∈ N_R`, Computation 2.8): the leaves `c_{k−1} = ℓ(h_k)`, `2 ≤ k ≤ 26`, are pairwise distinct. -/
lemma hleaf_distinct (hSH : SingularHyperbolic φ Λ) (hTS : TuckerSection φ Λ sd) (hIt : Itinerary φ sd)
    (hLSC : LeafSpaceConclusions φ Λ sd ld) {i k : ℕ} (hi : 2 ≤ i) (hik : i < k) (hk : k ≤ 26) :
    hleaf sd ld i ≠ hleaf sd ld k := by
  intro heq
  obtain ⟨hL, hR⟩ := hleaf_comp hSH hTS hIt hLSC
  have hstep : ∀ m, 1 ≤ m → m < 27 → hleaf sd ld (m + 1) = ld.toMap.g (hleaf sd ld m) :=
    fun m h1 h2 => (hleaf_step hSH hTS hIt hLSC h1 h2).2
  obtain ⟨p, hpk⟩ : ∃ p, k = i + p := ⟨k - i, by omega⟩
  subst hpk
  have hp : 0 < p := by omega
  have hper := periodic_of_repeat ld.toMap.g (hleaf sd ld) 27 hstep (by omega) hp (by omega)
    heq.symm 27 (by omega) le_rfl
  have hr : (27 - i) % p < p := Nat.mod_lt _ hp
  have := hL (i + (27 - i) % p) (by omega) (by omega)
  rw [← hper, hR] at this
  exact Comp.noConfusion this

/-- **(D) of Corollary 15.10 at `j = 9, 10, 11`, from Computation 2.9** (the proof of
Proposition 15.11): `c_j = ℓ(h_{j+1})` has the regular `Λ`-preimage `ℓ(q) ∈ J_R`, other than
`c_{j−1} ∈ J_L`. -/
lemma preimage_of_statementD (hSH : SingularHyperbolic φ Λ) (hTS : TuckerSection φ Λ sd) (hIt : Itinerary φ sd) (hStD : StatementD φ sd)
    (hLSC : LeafSpaceConclusions φ Λ sd ld) {j : ℕ} (hj1 : 9 ≤ j) (hj2 : j ≤ 11) :
    ∃ y ∈ Lset φ sd ld, ld.toMap.Reg y ∧ ld.toMap.g y = hleaf sd ld (j + 1) ∧
      y ≠ hleaf sd ld j := by
  obtain ⟨q, ⟨hqL, hqR⟩, hqΓ, hRqL, hleafq⟩ := hStD j hj1 hj2
  have hqst : q ∈ Nst sd Comp.R := (Nst_or_swap hLSC hqL Comp.R).resolve_right
    fun h => N_disjoint hIt hqR h.1
  have hRqΛ := R_mem_Lam hTS.R_maps hqL hqΓ
  have hRqst : sd.R q ∈ Nst sd Comp.L := (Nst_or_swap hLSC hRqΛ Comp.L).resolve_right
    fun h => N_disjoint hIt h.1 hRqL
  have hhL := hit_mem_Lam hSH hTS hIt (k := j + 1) (by omega) (by omega)
  have hhst : sd.γu (sd.th (j + 1)) ∈ Nst sd Comp.L :=
    (Nst_of_side hIt hLSC hhL).1 (hIt.h2_26 (j + 1) (by omega) (by omega))
  refine ⟨ell sd ld q, ⟨q, hqL, rfl⟩, (ell_R hIt hLSC hqL).1.2 hqΓ, ?_, ?_⟩
  · rw [← (ell_R hIt hLSC hqL).2 hqΓ, hleaf, ell_of_mem hIt hRqst, ell_of_mem hIt hhst,
      (hLSC.leaf_iff Comp.L _ hRqst _ hhst).1 hleafq]
  · intro h
    have h1 := congrArg Prod.fst h
    have hjL := (hleaf_comp hSH hTS hIt hLSC).1 j (by omega) (by omega)
    rw [ell_of_mem hIt hqst] at h1
    rw [hjL] at h1
    exact Comp.noConfusion h1

/-! ## The set `J_b` (Lemma 16.6) -/

section Analytic

variable {D : Set (Comp × ℝ)} {ψ : Comp × ℝ → ℝ} {r' : Comp → ℝ → ℝ}

/-- Local regularity of `g` at a regular leaf: a radius on which `g′` is continuous, `g` has
derivative `g′ ≠ 0`, the side of `0_X` is constant, and `|g′|` is bounded above and below. -/
lemma g_local (hLSC : LeafSpaceConclusions φ Λ sd ld) {X : Comp} {y : ℝ} (hy : y ∈ Icc xa xb)
    (hz : y ≠ ld.zero X) {P : ℝ → Prop} (hP : ∀ᶠ u in 𝓝 y, P u) :
    ∃ ε > 0, ∃ k G : ℝ, 0 < k ∧ ∀ u ∈ ball y ε, P u ∧ HasDerivAt (ld.gf X) (ld.gd X u) u ∧
      ld.gd X u ≠ 0 ∧ u ≠ ld.zero X ∧ decide (ld.zero X < u) = decide (ld.zero X < y) ∧
      k ≤ |ld.gd X u| ∧ |ld.gd X u| ≤ G := by
  obtain ⟨ε₁, hε₁, hgdc, hgd⟩ := hLSC.g_C1 X y hy hz
  have hgy := (hgd y (mem_ball_self hε₁)).2
  have hpos : 0 < |ld.gd X y| := abs_pos.2 hgy
  have hcont : ContinuousAt (fun u => |ld.gd X u|) y :=
    (hgdc.continuousAt (ball_mem_nhds y hε₁)).abs
  have hlow : ∀ᶠ u in 𝓝 y, |ld.gd X y| / 2 < |ld.gd X u| :=
    hcont.eventually (lt_mem_nhds (by linarith))
  have hup : ∀ᶠ u in 𝓝 y, |ld.gd X u| < |ld.gd X y| + 1 :=
    hcont.eventually (gt_mem_nhds (by linarith))
  have hne : ∀ᶠ u in 𝓝 y, u ≠ ld.zero X := isOpen_ne.mem_nhds hz
  have hside : ∀ᶠ u in 𝓝 y, decide (ld.zero X < u) = decide (ld.zero X < y) := by
    rcases lt_or_gt_of_ne hz with h | h
    · filter_upwards [gt_mem_nhds h] with u hu
      simp [not_lt.2 hu.le, not_lt.2 h.le]
    · filter_upwards [lt_mem_nhds h] with u hu
      simp [hu, h]
  have hball : ∀ᶠ u in 𝓝 y, u ∈ ball y ε₁ := ball_mem_nhds y hε₁
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.1
    (hP.and (hlow.and (hup.and (hne.and (hside.and hball)))))
  refine ⟨ε, hε, |ld.gd X y| / 2, |ld.gd X y| + 1, by linarith, fun u hu => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall hu
  exact ⟨h1, (hgd u h6).1, (hgd u h6).2, h4, h5, h2.le, h3.le⟩

lemma g_side (ld : LeafData) {X : Comp} {u y : ℝ}
    (hside : decide (ld.zero X < u) = decide (ld.zero X < y)) :
    ld.toMap.g (X, u) = ((ld.toMap.g (X, y)).1, ld.gf X u) := by
  show (ld.gc X (decide (ld.zero X < u)), ld.gf X u) = (ld.gc X (decide (ld.zero X < y)), ld.gf X u)
  rw [hside]

/-- **Lemma 16.6, forward invariance**: `y ∈ J_b` regular implies `g(y) ∈ J_b`. -/
lemma Jb_forward (hLSC : LeafSpaceConclusions φ Λ sd ld)
    (h7 : ∀ X y, (X, y) ∈ D → y ≠ ld.zero X →
      ld.toMap.g (X, y) ∈ D ∧ ψ (ld.toMap.g (X, y)) = (ψ (X, y) - r' X y) / ld.gd X y)
    (hr : ∀ X, ∀ y ∈ Icc xa xb, y ≠ ld.zero X → ∃ W ∈ 𝓝 y, ∃ K : ℝ,
      ∀ u ∈ W, (X, u) ∈ D → |r' X u| ≤ K)
    {X : Comp} {y : ℝ} (hy : y ∈ Icc xa xb) (hz : y ≠ ld.zero X) (hB : Jb D ψ X y) :
    Jb D ψ (ld.toMap.g (X, y)).1 (ld.toMap.g (X, y)).2 := by
  obtain ⟨Wr, hWr, K, hK⟩ := hr X y hy hz
  obtain ⟨W, hW, C, hC⟩ := hB
  obtain ⟨ε, hε, k, G, hk, hloc⟩ := g_local hLSC hy hz (P := fun u => u ∈ W ∧ u ∈ Wr)
    (Filter.inter_mem hW hWr)
  set a := ε / 2 with ha
  have ha0 : 0 < a := by positivity
  have hIcc : Icc (y - a) (y + a) ⊆ ball y ε := by
    intro u hu
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hm := strictMono_or_anti (convex_Icc (y - a) (y + a))
    (fun u hu => ⟨(hloc u (hIcc hu)).2.1, (hloc u (hIcc hu)).2.2.1⟩)
  have hcont : ContinuousOn (ld.gf X) (Icc (y - a) (y + a)) := fun u hu =>
    (hloc u (hIcc hu)).2.1.continuousAt.continuousWithinAt
  obtain ⟨W', hW', hW'sub⟩ := image_nhds ha0 hcont hm
  refine ⟨W', hW', (C + K) / k, ?_⟩
  have hS : ∀ u ∈ Ioo (y - a) (y + a), u ∈ ball y ε := fun u hu => hIcc (Ioo_subset_Icc_self hu)
  have key := null_bad_image (S := Ioo (y - a) (y + a)) (T := W')
    (P := fun u => (X, u) ∈ D ∧ |ψ (X, u)| ≤ C)
    (Q := fun v => ((ld.toMap.g (X, y)).1, v) ∈ D ∧
      |ψ ((ld.toMap.g (X, y)).1, v)| ≤ (C + K) / k)
    (fun u hu => (hloc u (hS u hu)).2.1) hW'sub ?_ ?_
  · refine measure_mono_null ?_ key
    rintro v ⟨hv, hbad⟩
    refine ⟨hv, fun ⟨hD, hle⟩ => ?_⟩
    rcases hbad with h | h
    · exact h hD
    · exact absurd hle (not_le.2 h)
  · intro u hu ⟨hD, hle⟩
    obtain ⟨⟨_, huWr⟩, _, hgd0, hne, hside, hkle, _⟩ := hloc u (hS u hu)
    obtain ⟨hgD, hψ⟩ := h7 X u hD hne
    rw [g_side ld hside] at hgD hψ
    refine ⟨hgD, ?_⟩
    rw [hψ, abs_div]
    have hrK := hK u huWr hD
    have hnum : |ψ (X, u) - r' X u| ≤ C + K := (abs_sub _ _).trans (add_le_add hle hrK)
    exact div_le_div₀ ((abs_nonneg _).trans hnum) hnum hk hkle
  · refine measure_mono_null ?_ hC
    rintro u ⟨hu, hbad⟩
    refine ⟨(hloc u (hS u hu)).1.1, ?_⟩
    by_contra h
    push Not at h
    exact hbad ⟨h.1, h.2⟩

/-- **Lemma 16.6**: `J_b` is open. -/
lemma Jb_open (X : Comp) : IsOpen {y | Jb D ψ X y} := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨W, hW, C, hC⟩
  obtain ⟨W', hW'sub, hW'o, hyW'⟩ := _root_.mem_nhds_iff.1 hW
  exact Filter.mem_of_superset (hW'o.mem_nhds hyW') fun y' hy' =>
    ⟨W, Filter.mem_of_superset (hW'o.mem_nhds hy') hW'sub, C, hC⟩

/-- `J_b ⊆ J`, since no leaf outside `J` lies in `D`. -/
lemma Jb_sub_J (hDJ : ∀ q ∈ D, q.2 ∈ Icc xa xb) {X : Comp} {y : ℝ} (hB : Jb D ψ X y) :
    y ∈ Icc xa xb := by
  obtain ⟨W, hW, C, hC⟩ := hB
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hW
  by_contra hy
  have hsub : ∀ S : Set ℝ, S ⊆ ball y ε → (∀ u ∈ S, u ∉ Icc xa xb) →
      S ⊆ {u ∈ W | (X, u) ∉ D ∨ C < |ψ (X, u)|} := fun S hS hout u hu =>
    ⟨hball (hS hu), Or.inl fun hD => hout u hu (hDJ _ hD)⟩
  rcases not_and_or.1 hy with h | h
  · have := measure_mono_null (hsub (Ioo (y - ε) y) (fun u hu => by
        rw [Real.ball_eq_Ioo]; exact ⟨hu.1, by linarith [hu.2]⟩)
      (fun u hu h' => h (by linarith [h'.1, hu.2]))) hC
    rw [Real.volume_Ioo] at this
    simp at this; linarith
  · have := measure_mono_null (hsub (Ioo y (y + ε)) (fun u hu => by
        rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hu.1], hu.2⟩)
      (fun u hu h' => h (by linarith [h'.2, hu.1]))) hC
    rw [Real.volume_Ioo] at this
    simp at this; linarith

/-- Blow-up of `ψ` at the leaf `(X, c)`: for every `M`, on some one-sided interval at `c`,
a.e. point lies in `D` and has `|ψ| ≥ M`. -/
def Blowup (D : Set (Comp × ℝ)) (ψ : Comp × ℝ → ℝ) (X : Comp) (c : ℝ) : Prop :=
  ∀ M : ℝ, ∃ ε > 0, ∃ b : Bool, volume {v ∈ sideI c ε b | (X, v) ∉ D ∨ |ψ (X, v)| < M} = 0

/-- A leaf in `J_b` is not a blow-up leaf (Section 16, the contradiction). -/
lemma Jb_blowup_false {X : Comp} {y : ℝ} (hB : Jb D ψ X y) (hU : Blowup D ψ X y) : False := by
  obtain ⟨W, hW, C, hC⟩ := hB
  obtain ⟨ε, hε, b, hb⟩ := hU (C + 1)
  obtain ⟨ρ, hρ, hρW⟩ := Metric.mem_nhds_iff.1 hW
  have hε' : 0 < min ε ρ := lt_min hε hρ
  have hsub : sideI y (min ε ρ) b ⊆
      {u ∈ W | (X, u) ∉ D ∨ C < |ψ (X, u)|} ∪
        {v ∈ sideI y ε b | (X, v) ∉ D ∨ |ψ (X, v)| < C + 1} := by
    intro u hu
    have huW : u ∈ W := hρW (ball_subset_ball (min_le_right ε ρ) (sideI_subset_ball b hu))
    by_cases hD : (X, u) ∈ D
    · by_cases hψ : C < |ψ (X, u)|
      · exact Or.inl ⟨huW, Or.inr hψ⟩
      · exact Or.inr ⟨sideI_mono (min_le_left ε ρ) b hu, Or.inr (by linarith [not_lt.1 hψ])⟩
    · exact Or.inl ⟨huW, Or.inl hD⟩
  have := measure_mono_null hsub (measure_union_null hC hb)
  exact (sideI_volume_pos hε' b).ne' this

/-- Transport of the blow-up (Section 16, by Lemma 16.5): a blow-up at a
regular leaf `c ∈ J_X` gives a blow-up at `g(c)`. -/
lemma blowup_forward (hLSC : LeafSpaceConclusions φ Λ sd ld)
    (h7 : ∀ X y, (X, y) ∈ D → y ≠ ld.zero X →
      ld.toMap.g (X, y) ∈ D ∧ ψ (ld.toMap.g (X, y)) = (ψ (X, y) - r' X y) / ld.gd X y)
    (hr : ∀ X, ∀ y ∈ Icc xa xb, y ≠ ld.zero X → ∃ W ∈ 𝓝 y, ∃ K : ℝ,
      ∀ u ∈ W, (X, u) ∈ D → |r' X u| ≤ K)
    {X : Comp} {c : ℝ} (hc : c ∈ Icc xa xb) (hz : c ≠ ld.zero X) (hU : Blowup D ψ X c) :
    Blowup D ψ (ld.toMap.g (X, c)).1 (ld.toMap.g (X, c)).2 := by
  intro M'
  obtain ⟨Wr, hWr, K, hK⟩ := hr X c hc hz
  obtain ⟨ε₀, hε₀, k, G, hk, hloc⟩ := g_local hLSC hc hz (P := fun u => u ∈ Wr) hWr
  obtain ⟨ε, hε, b, hb⟩ := hU (max M' 0 * G + K)
  set a := min ε (ε₀ / 2) with ha
  have ha0 : 0 < a := lt_min hε (by positivity)
  have hIcc : Icc (c - a) (c + a) ⊆ ball c ε₀ := by
    intro u hu
    rw [Real.ball_eq_Ioo]
    have : a ≤ ε₀ / 2 := min_le_right _ _
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hm := strictMono_or_anti (convex_Icc (c - a) (c + a))
    (fun u hu => ⟨(hloc u (hIcc hu)).2.1, (hloc u (hIcc hu)).2.2.1⟩)
  have hcont : ContinuousOn (ld.gf X) (Icc (c - a) (c + a)) := fun u hu =>
    (hloc u (hIcc hu)).2.1.continuousAt.continuousWithinAt
  obtain ⟨ε', hε', b', hsub⟩ := image_sideI ha0 hcont hm b
  refine ⟨ε', hε', b', ?_⟩
  have hS : ∀ u ∈ sideI c a b, u ∈ ball c ε₀ := fun u hu =>
    ball_subset_ball (by have : a ≤ ε₀ / 2 := min_le_right _ _; linarith) (sideI_subset_ball b hu)
  have key := null_bad_image (S := sideI c a b) (T := sideI (ld.gf X c) ε' b')
    (P := fun u => (X, u) ∈ D ∧ max M' 0 * G + K ≤ |ψ (X, u)|)
    (Q := fun v => ((ld.toMap.g (X, c)).1, v) ∈ D ∧ M' ≤ |ψ ((ld.toMap.g (X, c)).1, v)|)
    (fun u hu => (hloc u (hS u hu)).2.1) hsub ?_ ?_
  · refine measure_mono_null ?_ key
    rintro v ⟨hv, hbad⟩
    refine ⟨hv, fun ⟨hD, hle⟩ => ?_⟩
    rcases hbad with h | h
    · exact h hD
    · exact absurd hle (not_le.2 h)
  · intro u hu ⟨hD, hle⟩
    obtain ⟨huWr, _, hgd0, hne, hside, hkle, hGle⟩ := hloc u (hS u hu)
    obtain ⟨hgD, hψ⟩ := h7 X u hD hne
    rw [g_side ld hside] at hgD hψ
    refine ⟨hgD, ?_⟩
    rw [hψ, abs_div]
    have hrK := hK u huWr hD
    have hgpos : 0 < |ld.gd X u| := abs_pos.2 hgd0
    have hnum : max M' 0 * G ≤ |ψ (X, u) - r' X u| := by
      have := abs_sub_abs_le_abs_sub (ψ (X, u)) (r' X u)
      linarith
    calc M' ≤ max M' 0 := le_max_left _ _
      _ = max M' 0 * |ld.gd X u| / |ld.gd X u| := by field_simp
      _ ≤ max M' 0 * G / |ld.gd X u| := by
          gcongr
      _ ≤ |ψ (X, u) - r' X u| / |ld.gd X u| := by gcongr
  · refine measure_mono_null ?_ hb
    rintro u ⟨hu, hbad⟩
    refine ⟨sideI_mono (min_le_left _ _) b hu, ?_⟩
    by_contra h
    push Not at h
    exact hbad ⟨h.1, h.2⟩

/-- One-sided intervals lie on their side. -/
lemma sideI_sub_sideSet (c ε : ℝ) (b : Bool) : sideI c ε b ⊆ LeafMap.sideSet c b := by
  cases b
  · exact Ioo_subset_Iio_self
  · exact Ioo_subset_Ioi_self

/-- `cusp_image` and `cusp_image_left` for the side `b`. -/
lemma cusp_image_side {f : ℝ → ℝ} {z δ L : ℝ} (hδ : 0 < δ) (b : Bool)
    (hc : ContinuousOn f (sideI z δ b))
    (hm : StrictMonoOn f (sideI z δ b) ∨ StrictAntiOn f (sideI z δ b))
    (hL : Tendsto f (𝓝[LeafMap.sideSet z b] z) (𝓝 L)) :
    ∃ ε > 0, ∃ b' : Bool, sideI L ε b' ⊆ f '' sideI z δ b := by
  cases b
  · exact cusp_image_left hδ hc hm hL
  · exact cusp_image hδ hc hm hL

/-- The blow-up at `c₀ = ℓ(t⁻)` (Section 16): if `0_Z ∈ J_b`, the blow-up clause of
`PsiData` at `0_Z` and the cusp limit `g(y) → c₀` as `y → 0_Z` in `J_Z^+` give a blow-up at
`c₀`. -/
lemma blowup_cusp (hLSC : LeafSpaceConclusions φ Λ sd ld)
    (h7 : ∀ X y, (X, y) ∈ D → y ≠ ld.zero X →
      ld.toMap.g (X, y) ∈ D ∧ ψ (ld.toMap.g (X, y)) = (ψ (X, y) - r' X y) / ld.gd X y)
    {Z : Comp}
    (h13 : ∀ C M : ℝ, ∃ δ > 0, ∀ y, (Z, y) ∈ D → y ∈ sideI (ld.zero Z) δ (ld.up Z) →
      |ψ (Z, y)| ≤ C → M ≤ |ψ (ld.toMap.g (Z, y))|)
    (hB : Jb D ψ Z (ld.zero Z)) : Blowup D ψ Comp.R (ld.coord sd.tm) := by
  intro M
  obtain ⟨W, hW, C, hC⟩ := hB
  obtain ⟨δ, hδ, hδ13⟩ := h13 C M
  have hJn : Icc xa xb ∈ 𝓝 (ld.zero Z) :=
    Icc_mem_nhds (hLSC.zero_mem Z).1 (hLSC.zero_mem Z).2
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hW hJn)
  have hδ'0 : 0 < min δ ρ := lt_min hδ hρ
  have hIsub : ∀ u ∈ sideI (ld.zero Z) (min δ ρ) (ld.up Z),
      u ∈ W ∧ u ∈ Icc xa xb ∧ u ≠ ld.zero Z ∧ u ∈ sideI (ld.zero Z) δ (ld.up Z) := by
    intro u hu
    have hb : u ∈ ball (ld.zero Z) ρ :=
      ball_subset_ball (min_le_right δ ρ) (sideI_subset_ball (ld.up Z) hu)
    exact ⟨(hρsub hb).1, (hρsub hb).2,
      LeafMap.ne_of_mem_sideSet (sideI_sub_sideSet _ _ _ hu),
      sideI_mono (min_le_left δ ρ) (ld.up Z) hu⟩
  have hder : ∀ u ∈ sideI (ld.zero Z) (min δ ρ) (ld.up Z),
      HasDerivAt (ld.gf Z) (ld.gd Z u) u ∧ ld.gd Z u ≠ 0 := by
    intro u hu
    obtain ⟨_, hJ, hne, _⟩ := hIsub u hu
    obtain ⟨ε, hε, _, hd⟩ := hLSC.g_C1 Z u hJ hne
    exact hd u (mem_ball_self hε)
  have hm := strictMono_or_anti (convex_sideI (ld.zero Z) (min δ ρ) (ld.up Z)) hder
  have hcont : ContinuousOn (ld.gf Z) (sideI (ld.zero Z) (min δ ρ) (ld.up Z)) := fun u hu =>
    (hder u hu).1.continuousAt.continuousWithinAt
  obtain ⟨ε, hε, b, hsub⟩ := cusp_image_side hδ'0 (ld.up Z) hcont hm (hLSC.cusp_plus Z).2
  refine ⟨ε, hε, b, ?_⟩
  have key := null_bad_image (S := sideI (ld.zero Z) (min δ ρ) (ld.up Z))
    (T := sideI (ld.coord sd.tm) ε b)
    (P := fun u => (Z, u) ∈ D ∧ |ψ (Z, u)| ≤ C)
    (Q := fun v => (Comp.R, v) ∈ D ∧ M ≤ |ψ (Comp.R, v)|)
    (fun u hu => (hder u hu).1) hsub ?_ ?_
  · refine measure_mono_null ?_ key
    rintro v ⟨hv, hbad⟩
    refine ⟨hv, fun ⟨hD, hle⟩ => ?_⟩
    rcases hbad with h | h
    · exact h hD
    · exact absurd hle (not_le.2 h)
  · intro u hu ⟨hD, hle⟩
    obtain ⟨_, _, hne, hlt⟩ := hIsub u hu
    have hgu : ld.toMap.g (Z, u) = (Comp.R, ld.gf Z u) := by
      show (ld.gc Z (decide (ld.zero Z < u)), ld.gf Z u) = _
      rw [LeafMap.decide_of_mem_sideSet (sideI_sub_sideSet _ _ _ hu), (hLSC.cusp_plus Z).1]
    have hgD := (h7 Z u hD hne).1
    have hM := hδ13 u hD hlt hle
    rw [hgu] at hgD hM
    exact ⟨hgD, hM⟩
  · refine measure_mono_null ?_ hC
    rintro u ⟨hu, hbad⟩
    refine ⟨(hIsub u hu).1, ?_⟩
    by_contra h
    push Not at h
    exact hbad ⟨h.1, h.2⟩

end Analytic

/-- **The contradiction of Section 16** (Proposition 4.15 in the leaf-space
form). From the attracting set of `SingularHyperbolic`, `TuckerSection`, `Itinerary`, `StatementD`,
the conclusions of the leaf-space proposition, continuity of `R`, the point form of the cusp limit,
eventual expansion and the function `ψ` of `PsiData`: `False`. -/
theorem false_of_psiData (hSH : SingularHyperbolic φ Λ) (hTS : TuckerSection φ Λ sd) (hIt : Itinerary φ sd) (hStD : StatementD φ sd)
    (hLSC : LeafSpaceConclusions φ Λ sd ld) (hExp : ld.toMap.Expanding)
    (hRc : ∀ x ∈ sd.Nall \ sd.Γ φ, ContinuousWithinAt sd.R (sd.Nall \ sd.Γ φ) x)
    (hpf : ∀ (xs : ℕ → E3) (x z : E3), (∀ k, xs k ∈ sd.Nall \ sd.Γ φ) →
      Tendsto xs atTop (𝓝 x) → x ∈ sd.Γ φ → MapClusterPt z atTop (sd.R ∘ xs) →
        z = sd.tm ∨ z = symS sd.tm)
    (hA : PsiData Λ sd ld) : False := by
  obtain ⟨D, ψ, r', hDJ, h7, hr, hV, h13⟩ := hA.out
  have hG := good hLSC
  set O : Comp → Set ℝ := fun X => {y | Jb D ψ X y} with hOdef
  have hO : ld.toMap.FwdOpen O := by
    refine ⟨fun X => Jb_open X, fun X y hy => Jb_sub_J hDJ hy, fun q hq hreg => ?_⟩
    exact Jb_forward hLSC h7 hr (Jb_sub_J hDJ hq) hreg hq
  -- a leaf of `Λ` in `O` (Lemma 16.9)
  obtain ⟨X, a, b, C, hab, _, hmeet, hnull⟩ := hV
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨p, ⟨hpN, hpΛ⟩, hpc⟩ := hmeet _ hmid
  have hpL : p ∈ sd.Lam φ := by
    rw [hTS.Lam_eq]
    refine ⟨hpΛ, ?_⟩
    cases X
    · exact Or.inl hpN.1
    · exact Or.inr hpN.1
  have hv₀ : (X, (a + b) / 2) ∈ Lset φ sd ld := ⟨p, hpL, by rw [ell_of_mem hIt hpN, hpc]⟩
  have hv₀O : (a + b) / 2 ∈ O X := ⟨Ioo a b, Ioo_mem_nhds hmid.1 hmid.2, C, hnull⟩
  -- (L1)
  obtain ⟨Z, hZ⟩ := LeafMap.L1 hG hExp hO (p := (X, (a + b) / 2)) hv₀O
  -- (L2)
  set c₀ := ell sd ld sd.tm with hc₀def
  have hc : ∀ i ≤ 26, ld.toMap.g^[i] c₀ = hleaf sd ld (i + 1) := fun i hi =>
    (hleaf_iter hSH hTS hIt hLSC i hi).symm
  obtain ⟨j, hjO, hjreg⟩ := LeafMap.L2 hG hExp hO (Lset φ sd ld) (Lset_fwd hTS hIt hLSC)
    (Lset_dense hTS hIt hLSC) c₀ (ell sd ld (symS sd.tm))
    (Lset_pre hSH hTS hIt hLSC hRc hpf) hv₀ hv₀O
    (fun i hi => by
      rw [hc i (by omega)]
      exact ⟨_, hit_mem_Lam hSH hTS hIt (by omega) (by omega), rfl⟩)
    (fun i hi => by
      rw [hc i (by omega)]
      exact (hleaf_step hSH hTS hIt hLSC (by omega) (by omega)).1)
    (by
      rw [hc 9 (by omega), hc 10 (by omega), hc 11 (by omega)]
      exact ⟨hleaf_distinct hSH hTS hIt hLSC (by omega) (by omega) (by omega),
        hleaf_distinct hSH hTS hIt hLSC (by omega) (by omega) (by omega),
        hleaf_distinct hSH hTS hIt hLSC (by omega) (by omega) (by omega)⟩)
    (fun j hj1 hj2 => by
      rw [hc j (by omega), hc (j - 1) (by omega), show j - 1 + 1 = j by omega]
      exact preimage_of_statementD hSH hTS hIt hStD hLSC hj1 hj2)
  -- blow-up at `c₀` from `0_Z ∈ J_b`, transported to `c_j`
  have htmst : sd.tm ∈ Nst sd Comp.R :=
    (Nst_of_side hIt hLSC (hit_mem_Lam hSH hTS hIt le_rfl (by omega))).2 hIt.h1
  have hc₀ : c₀ = (Comp.R, ld.coord sd.tm) := ell_of_mem hIt htmst
  have hU0 : Blowup D ψ c₀.1 c₀.2 := by
    rw [hc₀]; exact blowup_cusp hLSC h7 (h13 Z) hZ
  have hJc₀ : c₀.2 ∈ Icc xa xb := by
    rw [hc₀]; exact (hLSC.coord_mem _ _ htmst).1
  have hUk : ∀ k ≤ j, Blowup D ψ (ld.toMap.g^[k] c₀).1 (ld.toMap.g^[k] c₀).2 := by
    intro k
    induction k with
    | zero => intro _; exact hU0
    | succ k ih =>
      intro hk
      have hJk : (ld.toMap.g^[k] c₀).2 ∈ Icc xa xb :=
        LeafMap.iter_mem_J hG hJc₀ k fun i hi => hjreg i (by omega)
      have := blowup_forward hLSC h7 hr hJk (hjreg k (by omega)) (ih (by omega))
      rw [Function.iterate_succ_apply']
      exact this
  exact Jb_blowup_false hjO (hUk j le_rfl)

/-- **Proposition 5.1**: `W_n(s; φ^T) < 1` for some `n`, for the chosen `s` (`W n` stands for
`W_n(s; φ^T)`). Proved by contradiction: the hypothesis `StepTransversality` turns `W_n ≥ 1` for all
`n` into `PsiData`, which `false_of_psiData` refutes. Continuity of `R` on `N ∖ Γ` enters as
`hRet`; it is proved from `FlowAndLyapunov`, `TuckerSection` and `Itinerary` in
`LorenzMap/ReturnMap.lean` (`returnMap_continuousWithinAt`). -/
theorem transversality {μ : ProbabilityMeasure E3} {V : E3 → ℝ} {c₀ : ℝ} {W : ℕ → ℝ}
    (hInp : Inputs φ Λ μ V c₀ sd)
    (hLS : StepLeafSpace φ Λ μ V c₀ sd ld)
    (hRet : ∀ x ∈ sd.Nall \ sd.Γ φ, ContinuousWithinAt sd.R (sd.Nall \ sd.Γ φ) x)
    (hPtF : StepPointForm φ Λ μ V c₀ sd) (hExpn : StepExpansion φ Λ μ V c₀ sd ld)
    (hTr : StepTransversality φ Λ μ V c₀ sd ld W) : ∃ n, W n < 1 := by
  by_contra h
  push Not at h
  have hLSC := hLS hInp
  have hE := hExpn hInp hLSC
  have hPF := hPtF hInp
  have h6 := hTr hInp hLSC h
  obtain ⟨hSH, _, _, _, hTS, hIt, hStD, _⟩ := hInp
  exact false_of_psiData hSH hTS hIt hStD hLSC hE hRet hPF h6

end LorenzMap
