/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LorenzMap.Interval

/-!
# Statements (L1) and (L2) on an abstract two-interval leaf space

The one-dimensional part of Section 15, for an abstract induced map. Everything
here is proved; the only hypotheses are those stated in each lemma.

The leaf space is `J = J_R ⊔ J_L`, a point of it a pair `(X, y)` with `y ∈ J_X = [lo, hi]`. The
induced map is `g(X, y) = (gc X (y > 0_X), gf X y)`, defined at the regular leaves `y ≠ 0_X`.

* `LeafMap.escape`: Lemma 15.5 (escape): an open set of leaves contains a leaf whose orbit
  reaches a singular leaf; from the eventual expansion of Lemma 15.4
  (`LeafMap.Expanding`).
* `LeafMap.chain`, `LeafMap.L1`: Proposition 15.6, statement (L1), in its component form.
* `LeafMap.core_fwd`, `LeafMap.core_meets`, `LeafMap.core_finite_compl`: Lemma 15.7 (the
  finite core) (a), (b), (c), in the form used.
* `LeafMap.L2`: Lemma 15.7, Proposition 15.9 and Corollary 15.10: (D) at
  three indices gives (L2).
* `LeafMap.finite_orbit_of_not_L2`: Theorem 15.8, the alternative (i)/(ii) for the
  leaves: if (L2) fails, the leaf orbit of `c₀` reaches a singular leaf outside `O` or is
  eventually periodic.
-/

open MeasureTheory Set Filter Topology Metric

noncomputable section

namespace LorenzMap

/-- The two components of Tucker's section `N = N_R ⊔ N_L`. -/
inductive Comp
  | R
  | L
  deriving DecidableEq

instance : Fintype Comp where
  elems := {Comp.R, Comp.L}
  complete := fun x => by cases x <;> simp

/-- The data of the induced map on the two-interval leaf space `J_R ⊔ J_L`, `J_X = [lo, hi]`. -/
structure LeafMap where
  lo : ℝ
  hi : ℝ
  /-- the coordinate of the singular leaf `0_X`. -/
  zero : Comp → ℝ
  /-- the component into which the side `{y > 0_X}` (`true`) or `{y < 0_X}` (`false`) is
  mapped. -/
  gc : Comp → Bool → Comp
  /-- the induced map on leaf coordinates, and its derivative. -/
  gf : Comp → ℝ → ℝ
  gd : Comp → ℝ → ℝ

namespace LeafMap

variable (G : LeafMap)

/-- `J_X = [lo, hi]`. -/
def J : Set ℝ := Icc G.lo G.hi

/-- The induced map `g`. -/
def g (q : Comp × ℝ) : Comp × ℝ := (G.gc q.1 (decide (G.zero q.1 < q.2)), G.gf q.1 q.2)

/-- `q` is a regular leaf: `q ≠ 0_R, 0_L`. -/
def Reg (q : Comp × ℝ) : Prop := q.2 ≠ G.zero q.1

/-- `g′` at a leaf. -/
def gd' (q : Comp × ℝ) : ℝ := G.gd q.1 q.2

/-- The properties of `g` that Proposition 14.7(iii) states on `J`: `g` maps regular
leaves of `J` into `J`, and is `C¹` with `g′ ≠ 0` on a neighbourhood of every regular leaf. -/
structure Good : Prop where
  maps : ∀ X, ∀ y ∈ G.J, y ≠ G.zero X → G.gf X y ∈ G.J
  C1 : ∀ X, ∀ y ∈ G.J, y ≠ G.zero X → ∃ ε > 0, ContinuousOn (G.gd X) (ball y ε) ∧
    ∀ u ∈ ball y ε, HasDerivAt (G.gf X) (G.gd X u) u ∧ G.gd X u ≠ 0

/-- The conclusion of Lemma 15.4 (eventual expansion), in product form:
`|(gⁿ)′(g^{k₁} y)| = ∏_{i<n} |g′(g^{k₁+i} y)| ≥ c₂ e^{θ n}` whenever `g^i(y)` is regular for
`i < k₁ + n`. (`θ` stands for `ω t_min` of the paper.) -/
def Expanding : Prop :=
  ∃ (k₁ : ℕ) (c₂ θ : ℝ), 0 < c₂ ∧ 0 < θ ∧ ∀ X, ∀ y ∈ G.J, ∀ n : ℕ,
    (∀ i < k₁ + n, G.Reg (G.g^[i] (X, y))) →
      c₂ * Real.exp (θ * n) ≤ ∏ i ∈ Finset.range n, |G.gd' (G.g^[k₁ + i] (X, y))|

variable {G}

lemma g_fst (q : Comp × ℝ) : (G.g q).1 = G.gc q.1 (decide (G.zero q.1 < q.2)) := rfl

lemma g_snd (q : Comp × ℝ) : (G.g q).2 = G.gf q.1 q.2 := rfl

/-- On a preconnected set of reals avoiding `z`, the side of `z` is constant. -/
lemma side_const {S : Set ℝ} (hS : IsPreconnected S) {z : ℝ} (hz : z ∉ S) {u v : ℝ}
    (hu : u ∈ S) (hv : v ∈ S) : decide (z < u) = decide (z < v) := by
  rw [decide_eq_decide]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact hz (hS.Icc_subset hv hu ⟨h', h.le⟩)
  · intro h
    by_contra h'
    push Not at h'
    exact hz (hS.Icc_subset hu hv ⟨h', h.le⟩)

lemma gd_ne (hG : G.Good) {q : Comp × ℝ} (hq : q.2 ∈ G.J) (hr : G.Reg q) : G.gd' q ≠ 0 := by
  obtain ⟨ε, hε, _, hd⟩ := hG.C1 q.1 q.2 hq hr
  exact (hd q.2 (mem_ball_self hε)).2

/-- Iterates stay in `J` along a regular orbit. -/
lemma iter_mem_J (hG : G.Good) {q : Comp × ℝ} (hq : q.2 ∈ G.J) :
    ∀ n, (∀ i < n, G.Reg (G.g^[i] q)) → (G.g^[n] q).2 ∈ G.J := by
  intro n
  induction n with
  | zero => intro _; exact hq
  | succ n ih =>
    intro hr
    rw [Function.iterate_succ_apply', g_snd]
    exact hG.maps _ _ (ih fun i hi => hr i (by omega)) (hr n (by omega))

/-- The chain rule along a regular orbit, on an open interval of leaves all of whose orbits are
regular: the `n`-th iterate stays in one component and has derivative `∏_{i<n} g′(g^i)`. -/
lemma iter_deriv (hG : G.Good) {X : Comp} {a b : ℝ}
    (hreg : ∀ u ∈ Ioo a b, u ∈ G.J ∧ ∀ n, G.Reg (G.g^[n] (X, u))) (n : ℕ) :
    ∃ Xn : Comp, ∀ u ∈ Ioo a b, (G.g^[n] (X, u)).1 = Xn ∧ (G.g^[n] (X, u)).2 ∈ G.J ∧
      HasDerivAt (fun v => (G.g^[n] (X, v)).2)
        (∏ i ∈ Finset.range n, G.gd' (G.g^[i] (X, u))) u := by
  induction n with
  | zero =>
    refine ⟨X, fun u hu => ⟨rfl, (hreg u hu).1, ?_⟩⟩
    simp only [Function.iterate_zero, id_eq, Finset.range_zero, Finset.prod_empty]
    exact hasDerivAt_id' u
  | succ n ih =>
    obtain ⟨Xn, hXn⟩ := ih
    set F : ℝ → ℝ := fun v => (G.g^[n] (X, v)).2 with hF
    have hcont : ContinuousOn F (Ioo a b) := fun u hu =>
      (hXn u hu).2.2.continuousAt.continuousWithinAt
    have hpre : IsPreconnected (F '' Ioo a b) := isPreconnected_Ioo.image F hcont
    have hregF : ∀ u ∈ Ioo a b, F u ≠ G.zero Xn := by
      intro u hu
      have := (hreg u hu).2 n
      unfold Reg at this
      rwa [(hXn u hu).1] at this
    have hz : G.zero Xn ∉ F '' Ioo a b := by
      rintro ⟨u, hu, hFu⟩
      exact hregF u hu hFu
    have hgn : ∀ v ∈ Ioo a b, G.g^[n + 1] (X, v) = G.g (Xn, F v) := fun v hv => by
      rw [Function.iterate_succ_apply']
      congr 1
      exact Prod.ext (hXn v hv).1 rfl
    refine ⟨G.gc Xn (decide (G.zero Xn < F ((a + b) / 2))), fun u hu => ?_⟩
    have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hgn u hu, g_fst]
      exact congrArg _ (side_const hpre hz (mem_image_of_mem F hu) (mem_image_of_mem F hmid))
    · rw [hgn u hu, g_snd]
      exact hG.maps Xn _ (hXn u hu).2.1 (hregF u hu)
    · obtain ⟨ε, hε, _, hd⟩ := hG.C1 Xn (F u) (hXn u hu).2.1 (hregF u hu)
      have h2 := (hd (F u) (mem_ball_self hε)).1.comp u (hXn u hu).2.2
      have heq : (fun v => (G.g^[n + 1] (X, v)).2) =ᶠ[𝓝 u] (G.gf Xn ∘ F) := by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
        rw [hgn v hv, g_snd]
        rfl
      rw [Finset.prod_range_succ]
      have : G.gd' (G.g^[n] (X, u)) = G.gd Xn (F u) := by
        simp only [gd', F]
        rw [(hXn u hu).1]
      rw [this, mul_comm]
      exact h2.congr_of_eventuallyEq heq

/-- **Lemma 15.5 (escape).** An open set of leaves of `J_X` contains a leaf with an
iterate on a singular leaf. -/
theorem escape (hG : G.Good) (hE : G.Expanding) (X : Comp) {I : Set ℝ} (hI : IsOpen I)
    {u₀ : ℝ} (hu₀ : u₀ ∈ I) (hIJ : I ⊆ G.J) : ∃ u ∈ I, ∃ n, ¬ G.Reg (G.g^[n] (X, u)) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k₁, c₂, θ, hc₂, hθ, hexp⟩ := hE
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI u₀ hu₀
  have hab : Ioo (u₀ - ε) (u₀ + ε) ⊆ I := by
    intro u hu
    apply hball
    rw [Real.ball_eq_Ioo]
    exact hu
  have hreg : ∀ u ∈ Ioo (u₀ - ε) (u₀ + ε), u ∈ G.J ∧ ∀ n, G.Reg (G.g^[n] (X, u)) :=
    fun u hu => ⟨hIJ (hab hu), hcon u (hab hu)⟩
  obtain ⟨X₁, hX₁⟩ := iter_deriv hG hreg k₁
  set F : ℝ → ℝ := fun v => (G.g^[k₁] (X, v)).2 with hF
  have hJi : ∀ u ∈ Ioo (u₀ - ε) (u₀ + ε), ∀ i, (G.g^[i] (X, u)).2 ∈ G.J := fun u hu i =>
    iter_mem_J hG (hreg u hu).1 i fun j _ => (hreg u hu).2 j
  have hprod_ne : ∀ u ∈ Ioo (u₀ - ε) (u₀ + ε), ∀ m,
      ∏ i ∈ Finset.range m, G.gd' (G.g^[i] (X, u)) ≠ 0 := by
    intro u hu m
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact gd_ne hG (hJi u hu i) ((hreg u hu).2 i)
  have hsub : Icc (u₀ - ε / 2) (u₀ + ε / 2) ⊆ Ioo (u₀ - ε) (u₀ + ε) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hm := strictMono_or_anti (convex_Icc (u₀ - ε / 2) (u₀ + ε / 2))
    (d := fun u => ∏ i ∈ Finset.range k₁, G.gd' (G.g^[i] (X, u)))
    (fun u hu => ⟨(hX₁ u (hsub hu)).2.2, hprod_ne u (hsub hu) k₁⟩)
  have hl : u₀ - ε / 2 ∈ Icc (u₀ - ε / 2) (u₀ + ε / 2) := ⟨le_rfl, by linarith⟩
  have hr : u₀ + ε / 2 ∈ Icc (u₀ - ε / 2) (u₀ + ε / 2) := ⟨by linarith, le_rfl⟩
  have hFne : F (u₀ - ε / 2) ≠ F (u₀ + ε / 2) := by
    rcases hm with hm | hm
    · exact (hm hl hr (by linarith)).ne
    · exact (hm hl hr (by linarith)).ne'
  have hFc : ContinuousOn F (Icc (u₀ - ε / 2) (u₀ + ε / 2)) := fun u hu =>
    (hX₁ u (hsub hu)).2.2.continuousAt.continuousWithinAt
  set α := min (F (u₀ - ε / 2)) (F (u₀ + ε / 2)) with hα
  set β := max (F (u₀ - ε / 2)) (F (u₀ + ε / 2)) with hβ
  have hαβ : α < β := min_lt_max.2 hFne
  have hsurj : ∀ v ∈ Ioo α β, ∃ u ∈ Ioo (u₀ - ε) (u₀ + ε), F u = v := by
    intro v hv
    rcases le_total (F (u₀ - ε / 2)) (F (u₀ + ε / 2)) with h | h
    · rw [hα, hβ, min_eq_left h, max_eq_right h] at hv
      obtain ⟨u, hu, hFu⟩ := intermediate_value_Ioo (by linarith) hFc hv
      exact ⟨u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, hFu⟩
    · rw [hα, hβ, min_eq_right h, max_eq_left h] at hv
      obtain ⟨u, hu, hFu⟩ := intermediate_value_Ioo' (by linarith) hFc hv
      exact ⟨u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, hFu⟩
  have hshift : ∀ u ∈ Ioo (u₀ - ε) (u₀ + ε), G.g^[k₁] (X, u) = (X₁, F u) := fun u hu =>
    Prod.ext (hX₁ u hu).1 rfl
  have hreg₁ : ∀ v ∈ Ioo α β, v ∈ G.J ∧ ∀ m, G.Reg (G.g^[m] (X₁, v)) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := hsurj v hv
    refine ⟨(hX₁ u hu).2.1, fun m => ?_⟩
    have := (hreg u hu).2 (m + k₁)
    rwa [Function.iterate_add_apply, hshift u hu] at this
  set α' := α + (β - α) / 4 with hα'
  set β' := β - (β - α) / 4 with hβ'
  have hαβ' : α' < β' := by rw [hα', hβ']; linarith
  have hsub' : Icc α' β' ⊆ Ioo α β := fun v hv =>
    ⟨by rw [hα'] at hv; linarith [hv.1], by rw [hβ'] at hv; linarith [hv.2]⟩
  have hwidth : 0 < β' - α' := by linarith
  set K := (G.hi - G.lo) / (c₂ * (β' - α')) with hK
  obtain ⟨m, hmK⟩ := exists_nat_gt (K / θ)
  obtain ⟨X₂, hX₂⟩ := iter_deriv hG hreg₁ m
  set Hm : ℝ → ℝ := fun v => (G.g^[m] (X₁, v)).2 with hHm
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Hm
    (fun v => ∏ i ∈ Finset.range m, G.gd' (G.g^[i] (X₁, v))) hαβ'
    (fun v hv => (hX₂ v (hsub' hv)).2.2.continuousAt.continuousWithinAt)
    (fun v hv => (hX₂ v (hsub' (Ioo_subset_Icc_self hv))).2.2)
  have hξ' : ξ ∈ Ioo α β := hsub' (Ioo_subset_Icc_self hξ)
  obtain ⟨u, hu, hFu⟩ := hsurj ξ hξ'
  have hlow := hexp X u (hIJ (hab hu)) m (fun i _ => (hreg u hu).2 i)
  have hprod : ∏ i ∈ Finset.range m, |G.gd' (G.g^[k₁ + i] (X, u))| =
      |∏ i ∈ Finset.range m, G.gd' (G.g^[i] (X₁, ξ))| := by
    rw [Finset.abs_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [add_comm, Function.iterate_add_apply, hshift u hu, hFu]
  rw [hprod, hslope, abs_div, abs_of_pos hwidth] at hlow
  have hJb : Hm β' ∈ G.J := (hX₂ β' (hsub' ⟨hαβ'.le, le_rfl⟩)).2.1
  have hJa : Hm α' ∈ G.J := (hX₂ α' (hsub' ⟨le_rfl, hαβ'.le⟩)).2.1
  have hup : |Hm β' - Hm α'| ≤ G.hi - G.lo := by
    rw [abs_le]
    constructor <;> linarith [hJa.1, hJa.2, hJb.1, hJb.2]
  have h1 : c₂ * Real.exp (θ * m) * (β' - α') ≤ G.hi - G.lo := by
    have := (le_div_iff₀ hwidth).1 hlow
    linarith
  have hexpm : K + 1 ≤ Real.exp (θ * m) := by
    have := Real.add_one_le_exp (θ * m)
    have hθm : K < θ * m := by
      rw [div_lt_iff₀ hθ] at hmK
      linarith
    linarith
  have hcw : 0 < c₂ * (β' - α') := mul_pos hc₂ hwidth
  have hKe : K * (c₂ * (β' - α')) = G.hi - G.lo := by
    rw [hK]; field_simp
  nlinarith

/-! ## Components of a forward-invariant open set of leaves -/

/-- A forward-invariant open set of leaves `O = (O_R, O_L)` inside `J`: the set `𝒪` of statements
(L1) and (L2) (Section 15). -/
structure FwdOpen (G : LeafMap) (O : Comp → Set ℝ) : Prop where
  isOpen : ∀ X, IsOpen (O X)
  subJ : ∀ X, O X ⊆ G.J
  fwd : ∀ q : Comp × ℝ, q.2 ∈ O q.1 → G.Reg q → (G.g q).2 ∈ O (G.g q).1

/-- The component of `O_{p.1}` containing `p.2`. -/
def comp (O : Comp → Set ℝ) (p : Comp × ℝ) : Set ℝ := connectedComponentIn (O p.1) p.2

/-- The side `{y > z}` (`true`) or `{y < z}` (`false`) of `z`. -/
def sideSet (z : ℝ) : Bool → Set ℝ
  | true => Ioi z
  | false => Iio z

lemma mem_sideSet {z u : ℝ} (hu : u ≠ z) : u ∈ sideSet z (decide (z < u)) := by
  by_cases h : z < u
  · simp only [h, decide_true, sideSet, mem_Ioi]
  · simp only [h, decide_false, sideSet, mem_Iio]
    exact lt_of_le_of_ne (not_lt.1 h) hu

lemma decide_of_mem_sideSet {z u : ℝ} {b : Bool} (hu : u ∈ sideSet z b) :
    decide (z < u) = b := by
  cases b
  · simp only [sideSet, mem_Iio] at hu
    simp [not_lt.2 hu.le]
  · simp only [sideSet, mem_Ioi] at hu
    simp [hu]

lemma ne_of_mem_sideSet {z u : ℝ} {b : Bool} (hu : u ∈ sideSet z b) : u ≠ z := by
  cases b
  · exact ne_of_lt hu
  · exact ne_of_gt hu

lemma ordConnected_sideSet (z : ℝ) (b : Bool) : (sideSet z b).OrdConnected := by
  cases b <;> simp only [sideSet] <;> infer_instance

/-- `g` maps a preconnected set of leaves of `O_X` on one side of `0_X` into the component of the
image of any of its points. -/
lemma image_in_comp (hG : G.Good) {O : Comp → Set ℝ} (hO : FwdOpen G O) {X : Comp} {b : Bool}
    {S : Set ℝ} (hS : IsPreconnected S) (hSO : S ⊆ O X ∩ sideSet (G.zero X) b) {s₀ : ℝ}
    (hs₀ : s₀ ∈ S) :
    ∀ u ∈ S, (G.g (X, u)).1 = (G.g (X, s₀)).1 ∧ (G.g (X, u)).2 ∈ comp O (G.g (X, s₀)) := by
  have hside : ∀ u ∈ S, (G.g (X, u)).1 = G.gc X b := fun u hu => by
    rw [g_fst]; exact congrArg _ (decide_of_mem_sideSet (hSO hu).2)
  have hcont : ContinuousOn (G.gf X) S := by
    intro u hu
    obtain ⟨ε, hε, _, hd⟩ := hG.C1 X u (hO.subJ X (hSO hu).1) (ne_of_mem_sideSet (hSO hu).2)
    exact (hd u (mem_ball_self hε)).1.continuousAt.continuousWithinAt
  have himg : G.gf X '' S ⊆ O (G.gc X b) := by
    rintro _ ⟨u, hu, rfl⟩
    have := hO.fwd (X, u) (hSO hu).1 (ne_of_mem_sideSet (hSO hu).2)
    rwa [hside u hu] at this
  have hsub := (hS.image _ hcont).subset_connectedComponentIn (mem_image_of_mem _ hs₀) himg
  intro u hu
  refine ⟨by rw [hside u hu, hside s₀ hs₀], ?_⟩
  simp only [comp, hside s₀ hs₀, g_snd]
  exact hsub (mem_image_of_mem _ hu)

/-- A component with no singular leaf is mapped by `g` into the component of the image of its base
point. -/
lemma comp_step (hG : G.Good) {O : Comp → Set ℝ} (hO : FwdOpen G O) {p : Comp × ℝ}
    (hp : p.2 ∈ O p.1) (hnc : G.zero p.1 ∉ comp O p) :
    ∀ u ∈ comp O p, (G.g (p.1, u)).1 = (G.g p).1 ∧ (G.g (p.1, u)).2 ∈ comp O (G.g p) := by
  have hpc : p.2 ∈ comp O p := mem_connectedComponentIn hp
  have hS : IsPreconnected (comp O p) := isPreconnected_connectedComponentIn
  have hsub : comp O p ⊆ O p.1 ∩ sideSet (G.zero p.1) (decide (G.zero p.1 < p.2)) := by
    intro u hu
    refine ⟨connectedComponentIn_subset _ _ hu, ?_⟩
    have hne : u ≠ G.zero p.1 := fun h => hnc (h ▸ hu)
    rw [side_const hS hnc hpc hu]
    exact mem_sideSet hne
  exact image_in_comp hG hO hS hsub hpc

/-- A component is *central* if it contains a singular leaf. -/
def Central (O : Comp → Set ℝ) (p : Comp × ℝ) : Prop := G.zero p.1 ∈ comp O p

/-- The orbit of a component before it becomes central: `g^i` maps `comp p` into `comp (g^i p)`. -/
lemma chain_aux (hG : G.Good) {O : Comp → Set ℝ} (hO : FwdOpen G O) {p : Comp × ℝ}
    (hp : p.2 ∈ O p.1) (n : ℕ) (hnc : ∀ i < n, ¬ G.Central O (G.g^[i] p)) :
    (G.g^[n] p).2 ∈ O (G.g^[n] p).1 ∧ ∀ u ∈ comp O p,
      (G.g^[n] (p.1, u)).1 = (G.g^[n] p).1 ∧ (G.g^[n] (p.1, u)).2 ∈ comp O (G.g^[n] p) := by
  induction n with
  | zero => exact ⟨hp, fun u hu => ⟨rfl, hu⟩⟩
  | succ n ih =>
    obtain ⟨hpn, hu⟩ := ih fun i hi => hnc i (by omega)
    have hncn := hnc n (by omega)
    have hreg : G.Reg (G.g^[n] p) := fun h => hncn (by
      unfold Central; rw [← h]; exact mem_connectedComponentIn hpn)
    refine ⟨?_, fun u hu' => ?_⟩
    · rw [Function.iterate_succ_apply']
      exact hO.fwd _ hpn hreg
    · obtain ⟨h1, h2⟩ := hu u hu'
      have hstep := comp_step hG hO hpn hncn _ h2
      have he : G.g^[n] (p.1, u) = ((G.g^[n] p).1, (G.g^[n] (p.1, u)).2) := Prod.ext h1 rfl
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', he]
      exact hstep

/-- **Proposition 15.6** in component form: the component of a leaf of `O` has an iterate
that is central, the earlier ones not. -/
theorem chain (hG : G.Good) (hE : G.Expanding) {O : Comp → Set ℝ} (hO : FwdOpen G O)
    {p : Comp × ℝ} (hp : p.2 ∈ O p.1) :
    ∃ n, G.Central O (G.g^[n] p) ∧ ∀ i < n, ¬ G.Central O (G.g^[i] p) := by
  classical
  by_cases h : ∃ n, G.Central O (G.g^[n] p)
  · exact ⟨Nat.find h, Nat.find_spec h, fun i hi => Nat.find_min h hi⟩
  · exfalso
    push Not at h
    have hall := fun n => chain_aux hG hO hp n fun i _ => h i
    obtain ⟨u, hu, n, hn⟩ := escape hG hE p.1 ((hO.isOpen p.1).connectedComponentIn)
      (mem_connectedComponentIn hp) ((connectedComponentIn_subset _ _).trans (hO.subJ p.1))
    obtain ⟨h1, h2⟩ := (hall n).2 u hu
    apply h n
    unfold Central
    unfold Reg at hn
    push Not at hn
    rw [← h1, ← hn]
    exact h2

/-- **Proposition 15.6, statement (L1)**: a forward-invariant open set of leaves that is
nonempty contains a singular leaf. -/
theorem L1 (hG : G.Good) (hE : G.Expanding) {O : Comp → Set ℝ} (hO : FwdOpen G O)
    {p : Comp × ℝ} (hp : p.2 ∈ O p.1) : ∃ Z, G.zero Z ∈ O Z := by
  obtain ⟨n, hn, _⟩ := chain hG hE hO hp
  exact ⟨_, connectedComponentIn_subset _ _ hn⟩

/-! ## The finite core (Lemma 15.7) -/

/-- The leaves of the central component of `0_Z` on the side `b`. -/
def sideK (O : Comp → Set ℝ) (Z : Comp) (b : Bool) : Set ℝ :=
  comp O (Z, G.zero Z) ∩ sideSet (G.zero Z) b

open Classical in
/-- The length of the chain from `q` to a central component (`0` if there is none). -/
def chainLen (O : Comp → Set ℝ) (q : Comp × ℝ) : ℕ :=
  if h : ∃ n, G.Central O (G.g^[n] q) then Nat.find h else 0

open Classical in
/-- The base point of the chain of the side `b` of the central component of `0_Z`. -/
def chainBase (O : Comp → Set ℝ) (Z : Comp) (b : Bool) : Comp × ℝ :=
  if h : (G.sideK O Z b).Nonempty then G.g (Z, h.some) else (Z, G.zero Z)

open Classical in
/-- The points whose components make up the finite core `U_C` of Lemma 15.7: the singular
leaves in `O`, and the chains from the two sides of each central component. -/
def coreFin (O : Comp → Set ℝ) : Finset (Comp × ℝ) :=
  Finset.univ.biUnion fun Z : Comp =>
    if G.zero Z ∈ O Z then
      {(Z, G.zero Z)} ∪ Finset.univ.biUnion fun b : Bool =>
        if (G.sideK O Z b).Nonempty then
          (Finset.range (G.chainLen O (G.chainBase O Z b) + 1)).image
            fun i => G.g^[i] (G.chainBase O Z b)
        else ∅
    else ∅

/-- The finite core `U_C` of Lemma 15.7, fibre by fibre. -/
def core (O : Comp → Set ℝ) (X : Comp) : Set ℝ :=
  ⋃ p ∈ {p ∈ G.coreFin O | p.1 = X}, comp O p

lemma comp_eq_of_mem {O : Comp → Set ℝ} {p p' : Comp × ℝ} (h1 : p.1 = p'.1)
    (h2 : p.2 ∈ comp O p') : comp O p = comp O p' := by
  unfold comp at *
  rw [h1]
  exact (connectedComponentIn_eq h2).symm

lemma mem_comp_self {O : Comp → Set ℝ} {p : Comp × ℝ} (hp : p.2 ∈ O p.1) : p.2 ∈ comp O p :=
  mem_connectedComponentIn hp

/-- The chain from the side `b` of a central component: it is inside `O`, it is non-central before
its last point, and its last point is central. -/
lemma chainBase_spec (hG : G.Good) (hE : G.Expanding) {O : Comp → Set ℝ} (hO : FwdOpen G O)
    {Z : Comp} {b : Bool} (_hZ : G.zero Z ∈ O Z) (hK : (G.sideK O Z b).Nonempty) :
    let q := G.chainBase O Z b
    (∀ i ≤ G.chainLen O q, (G.g^[i] q).2 ∈ O (G.g^[i] q).1) ∧
      G.Central O (G.g^[G.chainLen O q] q) ∧ (∀ i < G.chainLen O q, ¬ G.Central O (G.g^[i] q)) ∧
      q.1 = (G.g (Z, hK.some)).1 ∧ q.2 ∈ comp O (G.g (Z, hK.some)) := by
  classical
  intro q
  have hq : q = G.g (Z, hK.some) := by simp only [q, chainBase, dif_pos hK]
  have hsome := hK.some_mem
  have hsO : hK.some ∈ O Z := connectedComponentIn_subset _ _ hsome.1
  have hqO : q.2 ∈ O q.1 := by
    rw [hq]; exact hO.fwd (Z, hK.some) hsO (ne_of_mem_sideSet hsome.2)
  have hex : ∃ n, G.Central O (G.g^[n] q) := by
    obtain ⟨n, hn, _⟩ := chain hG hE hO hqO; exact ⟨n, hn⟩
  have hlen : G.chainLen O q = Nat.find hex := by simp only [chainLen, dif_pos hex]
  have hmin : ∀ i < G.chainLen O q, ¬ G.Central O (G.g^[i] q) := fun i hi =>
    Nat.find_min hex (hlen ▸ hi)
  refine ⟨fun i hi => ?_, hlen ▸ Nat.find_spec hex, hmin, by rw [hq], ?_⟩
  · exact (chain_aux hG hO hqO i fun j hj => hmin j (by omega)).1
  · rw [← hq]; exact mem_comp_self hqO

/-- A component of the core containing a singular leaf has its singular leaf in `O` and equals the
central component of that leaf. -/
lemma central_eq {O : Comp → Set ℝ} {p : Comp × ℝ} (hc : G.Central O p) :
    G.zero p.1 ∈ O p.1 ∧ comp O p = comp O (p.1, G.zero p.1) :=
  ⟨connectedComponentIn_subset _ _ hc, (comp_eq_of_mem (p := (p.1, G.zero p.1)) (p' := p) rfl hc).symm⟩

lemma mem_coreFin_center {O : Comp → Set ℝ} {Z : Comp} (hZ : G.zero Z ∈ O Z) :
    (Z, G.zero Z) ∈ G.coreFin O := by
  classical
  simp only [coreFin, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨Z, by rw [if_pos hZ]; exact Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩

lemma mem_coreFin_chain {O : Comp → Set ℝ} {Z : Comp} {b : Bool} (hZ : G.zero Z ∈ O Z)
    (hK : (G.sideK O Z b).Nonempty) {i : ℕ}
    (hi : i ≤ G.chainLen O (G.chainBase O Z b)) :
    G.g^[i] (G.chainBase O Z b) ∈ G.coreFin O := by
  classical
  simp only [coreFin, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨Z, ?_⟩
  rw [if_pos hZ]
  refine Finset.mem_union_right _ ?_
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨b, ?_⟩
  rw [if_pos hK]
  exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩

lemma mem_coreFin (p : Comp × ℝ) {O : Comp → Set ℝ} (hp : p ∈ G.coreFin O) :
    ∃ Z, G.zero Z ∈ O Z ∧ (p = (Z, G.zero Z) ∨ ∃ b, (G.sideK O Z b).Nonempty ∧
      ∃ i ≤ G.chainLen O (G.chainBase O Z b), p = G.g^[i] (G.chainBase O Z b)) := by
  classical
  simp only [coreFin, Finset.mem_biUnion, Finset.mem_univ, true_and] at hp
  obtain ⟨Z, hZ⟩ := hp
  by_cases hZO : G.zero Z ∈ O Z
  · rw [if_pos hZO] at hZ
    refine ⟨Z, hZO, ?_⟩
    rcases Finset.mem_union.1 hZ with h | h
    · exact Or.inl (Finset.mem_singleton.1 h)
    · right
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at h
      obtain ⟨b, hb⟩ := h
      by_cases hK : (G.sideK O Z b).Nonempty
      · rw [if_pos hK] at hb
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
        exact ⟨b, hK, i, by rw [Finset.mem_range] at hi; omega, rfl⟩
      · rw [if_neg hK] at hb; simp at hb
  · rw [if_neg hZO] at hZ; simp at hZ

/-- Every point of `coreFin` is a leaf of `O`. -/
lemma coreFin_mem_O (hG : G.Good) (hE : G.Expanding) {O : Comp → Set ℝ} (hO : FwdOpen G O)
    {p : Comp × ℝ} (hp : p ∈ G.coreFin O) : p.2 ∈ O p.1 := by
  obtain ⟨Z, hZ, h⟩ := mem_coreFin p hp
  rcases h with rfl | ⟨b, hK, i, hi, rfl⟩
  · exact hZ
  · exact (chainBase_spec hG hE hO hZ hK).1 i hi

/-- **Lemma 15.7(a)**: the finite core is forward invariant, and lies in `O`. -/
theorem core_fwd (hG : G.Good) (hE : G.Expanding) {O : Comp → Set ℝ} (hO : FwdOpen G O) :
    FwdOpen G (G.core O) ∧ ∀ X, G.core O X ⊆ O X := by
  classical
  have hsubO : ∀ X, G.core O X ⊆ O X := by
    intro X u hu
    simp only [core, mem_iUnion, Finset.mem_filter] at hu
    obtain ⟨p, ⟨_, rfl⟩, hu⟩ := hu
    exact connectedComponentIn_subset _ _ hu
  -- membership in the core through a point of `coreFin`
  have hmem : ∀ q : Comp × ℝ, ∀ p ∈ G.coreFin O, q.1 = p.1 → q.2 ∈ comp O p →
      q.2 ∈ G.core O q.1 := by
    intro q p hp h1 h2
    simp only [core, mem_iUnion, Finset.mem_filter]
    exact ⟨p, ⟨hp, h1.symm⟩, h2⟩
  -- the central case: a regular leaf of a central component of the core
  have hcentral : ∀ Z, G.zero Z ∈ O Z → ∀ u ∈ comp O (Z, G.zero Z), u ≠ G.zero Z →
      (G.g (Z, u)).2 ∈ G.core O (G.g (Z, u)).1 := by
    intro Z hZ u hu hne
    set b := decide (G.zero Z < u)
    have hK : (G.sideK O Z b).Nonempty := ⟨u, hu, mem_sideSet hne⟩
    obtain ⟨_, _, _, hq1, hq2⟩ := chainBase_spec hG hE hO hZ hK
    have hS : IsPreconnected (G.sideK O Z b) :=
      (isPreconnected_connectedComponentIn.ordConnected.inter
        (ordConnected_sideSet _ b)).isPreconnected
    have hSO : G.sideK O Z b ⊆ O Z ∩ sideSet (G.zero Z) b := fun v hv =>
      ⟨connectedComponentIn_subset _ _ hv.1, hv.2⟩
    obtain ⟨h1, h2⟩ := image_in_comp hG hO hS hSO hK.some_mem u ⟨hu, mem_sideSet hne⟩
    have hcomp := comp_eq_of_mem hq1 hq2
    refine hmem (G.g (Z, u)) (G.chainBase O Z b) (mem_coreFin_chain hZ hK (Nat.zero_le _))
      (h1.trans hq1.symm) ?_
    rw [hcomp]
    exact h2
  refine ⟨⟨fun X => ?_, fun X => (hsubO X).trans (hO.subJ X), ?_⟩, hsubO⟩
  · simp only [core]
    exact isOpen_biUnion fun p _ => (hO.isOpen p.1).connectedComponentIn
  · intro q hq hreg
    simp only [core, mem_iUnion, Finset.mem_filter] at hq
    obtain ⟨p, ⟨hp, hpq⟩, hqp⟩ := hq
    have hpO := coreFin_mem_O hG hE hO hp
    by_cases hc : G.Central O p
    · -- `q` lies in the central component of `0_{p.1}`
      obtain ⟨hZ, hceq⟩ := central_eq hc
      have hq' : q = (p.1, q.2) := Prod.ext hpq.symm rfl
      rw [hq']
      refine hcentral p.1 hZ q.2 (hceq ▸ hqp) ?_
      intro h; apply hreg; rw [h, hpq]
    · -- a non-central component: `g` maps it into the component of `g p`
      have hstep := comp_step hG hO hpO hc q.2 hqp
      have hq' : q = (p.1, q.2) := Prod.ext hpq.symm rfl
      rw [hq']
      obtain ⟨Z, hZ, hp'⟩ := mem_coreFin p hp
      rcases hp' with rfl | ⟨b, hK, i, hi, rfl⟩
      · exact absurd (mem_comp_self hZ) hc
      · obtain ⟨hinO, hlast, hmin, _, _⟩ := chainBase_spec hG hE hO hZ hK
        have hi' : i < G.chainLen O (G.chainBase O Z b) := by
          rcases lt_or_eq_of_le hi with h | h
          · exact h
          · exact absurd (h ▸ hlast) hc
        have hnext : G.g (G.g^[i] (G.chainBase O Z b)) ∈ G.coreFin O := by
          rw [show G.g (G.g^[i] (G.chainBase O Z b)) = G.g^[i + 1] (G.chainBase O Z b) from
            (Function.iterate_succ_apply' _ _ _).symm]
          exact mem_coreFin_chain hZ hK hi'
        have hnO : (G.g (G.g^[i] (G.chainBase O Z b))).2 ∈ O (G.g (G.g^[i] (G.chainBase O Z b))).1 := by
          rw [show G.g (G.g^[i] (G.chainBase O Z b)) = G.g^[i + 1] (G.chainBase O Z b) from
            (Function.iterate_succ_apply' _ _ _).symm]
          exact hinO (i + 1) hi'
        exact hmem _ _ hnext hstep.1 (by rw [← (comp_eq_of_mem rfl (mem_comp_self hnO))]; exact hstep.2)

/-- **Lemma 15.7(b)**, the part used: if `O` contains a leaf `v₀` of a forward-invariant
set `L` of leaves, so does the core. -/
theorem core_meets (hG : G.Good) (hE : G.Expanding) {O : Comp → Set ℝ} (hO : FwdOpen G O)
    {Lset : Set (Comp × ℝ)} (hLfwd : ∀ q ∈ Lset, G.Reg q → G.g q ∈ Lset)
    {v₀ : Comp × ℝ} (hv₀ : v₀ ∈ Lset) (hv₀O : v₀.2 ∈ O v₀.1) :
    ∃ q ∈ Lset, q.2 ∈ G.core O q.1 := by
  classical
  obtain ⟨n, hn, hmin⟩ := chain hG hE hO hv₀O
  have haux := chain_aux hG hO hv₀O n hmin
  have hreg : ∀ i < n, G.Reg (G.g^[i] v₀) := fun i hi h => hmin i hi (by
    unfold Central; rw [← h]
    exact mem_comp_self (chain_aux hG hO hv₀O i fun j hj => hmin j (by omega)).1)
  have hL : ∀ i ≤ n, G.g^[i] v₀ ∈ Lset := by
    intro i
    induction i with
    | zero => intro _; exact hv₀
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply']
      exact hLfwd _ (ih (by omega)) (hreg i (by omega))
  refine ⟨_, hL n le_rfl, ?_⟩
  obtain ⟨hZ, hceq⟩ := central_eq hn
  simp only [core, mem_iUnion, Finset.mem_filter]
  refine ⟨((G.g^[n] v₀).1, G.zero (G.g^[n] v₀).1), ⟨mem_coreFin_center hZ, rfl⟩, ?_⟩
  rw [← hceq]
  exact mem_comp_self haux.1

/-- The points of the closure of a bounded order-connected set of reals that are not in it are its
two ends. -/
lemma closure_diff_ends {I : Set ℝ} {lo hi : ℝ} (hI : I.OrdConnected) (hb : I ⊆ Icc lo hi)
    {x : ℝ} (hx : x ∈ closure I) (hxI : x ∉ I) : x = sInf I ∨ x = sSup I := by
  have hne : I.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hx
    exact hx
  have hbb : BddBelow I := ⟨lo, fun y hy => (hb hy).1⟩
  have hba : BddAbove I := ⟨hi, fun y hy => (hb hy).2⟩
  have h1 : sInf I ≤ x := closure_minimal (fun y hy => csInf_le hbb hy) isClosed_Ici hx
  have h2 : x ≤ sSup I := closure_minimal (fun y hy => le_csSup hba hy) isClosed_Iic hx
  by_contra h
  push Not at h
  obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt hne (lt_of_le_of_ne h1 (Ne.symm h.1))
  obtain ⟨c, hc, hxc⟩ := exists_lt_of_lt_csSup hne (lt_of_le_of_ne h2 h.2)
  exact hxI (hI.out ha hc ⟨hax.le, hxc.le⟩)

/-- **Lemma 15.7(c)**: if every leaf of `L` lies in the closure of the core, all but
finitely many lie in the core. -/
theorem core_finite_compl {O : Comp → Set ℝ} (hO : FwdOpen G O) (Lset : Set (Comp × ℝ))
    (hcl : ∀ q ∈ Lset, q.2 ∈ closure (G.core O q.1)) :
    {q ∈ Lset | q.2 ∉ G.core O q.1}.Finite := by
  classical
  set P := G.coreFin O
  have hfin : (((P ×ˢ (Finset.univ : Finset Bool)).image fun pb : (Comp × ℝ) × Bool =>
      (pb.1.1, if pb.2 then sInf (comp O pb.1) else sSup (comp O pb.1))) : Set (Comp × ℝ)).Finite :=
    Finset.finite_toSet _
  refine hfin.subset ?_
  rintro q ⟨hqL, hqU⟩
  have hc := hcl q hqL
  simp only [core] at hc hqU
  have hcb := Set.Finite.closure_biUnion
    (Finset.finite_toSet ((G.coreFin O).filter fun p => p.1 = q.1)) (comp O)
  simp only [Finset.coe_filter, Set.mem_setOf_eq] at hcb
  simp only [Finset.mem_filter] at hc hqU
  rw [hcb] at hc
  simp only [mem_iUnion] at hc
  obtain ⟨p, ⟨hp, hp1⟩, hcp⟩ := hc
  have hnot : q.2 ∉ comp O p := fun h => hqU (mem_iUnion₂.2 ⟨p, by simp [hp, hp1], h⟩)
  have hends := closure_diff_ends isPreconnected_connectedComponentIn.ordConnected
    ((connectedComponentIn_subset _ _).trans (hO.subJ p.1)) hcp hnot
  simp only [Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_product, Finset.mem_univ,
    and_true, Prod.exists]
  rcases hends with h | h
  · exact ⟨p.1, p.2, true, hp, Prod.ext (by simp [hp1]) (by simp [comp, h])⟩
  · exact ⟨p.1, p.2, false, hp, Prod.ext (by simp [hp1]) (by simp [comp, h])⟩

/-- **Statement (L2)** (Lemma 15.7, Theorem 15.8, Proposition 15.9 and Corollary 15.10, in the abstract form). Let `O` be a forward-invariant
open set of leaves containing a leaf of `L` (the leaves meeting `Λ`). Suppose
* `L` is forward invariant, and lies in the closure of every forward-invariant open set of leaves
  that meets it (transitivity, as in Lemma 15.7(c));
* every leaf of `L` other than `c₀`, `c₀′` has a regular `Λ`-preimage in `L` (Lemma 12.5);
* `c_j = g^j(c₀)`, `j ≤ 11`, lie in `L`, `c₀, …, c₁₀` are regular, `c₉, c₁₀, c₁₁` are distinct;
* (D): `c₉, c₁₀, c₁₁` each have a regular `Λ`-preimage other than `c_{j−1}`.

Then `O` contains some `c_j` with `c₀, …, c_{j−1}` regular. (Proposition 15.11 asks for
`j ≥ 1`; the conclusion here allows `j = 0`, which is all the proof of Proposition 4.15
needs.) -/
theorem L2 (hG : G.Good) (hE : G.Expanding) {O : Comp → Set ℝ} (hO : FwdOpen G O)
    (Lset : Set (Comp × ℝ)) (hLfwd : ∀ q ∈ Lset, G.Reg q → G.g q ∈ Lset)
    (hLdense : ∀ U : Comp → Set ℝ, FwdOpen G U → (∃ q ∈ Lset, q.2 ∈ U q.1) →
      ∀ q ∈ Lset, q.2 ∈ closure (U q.1))
    (c₀ c₀' : Comp × ℝ)
    (hLpre : ∀ q ∈ Lset, q ≠ c₀ → q ≠ c₀' → ∃ q' ∈ Lset, G.Reg q' ∧ G.g q' = q)
    {v₀ : Comp × ℝ} (hv₀ : v₀ ∈ Lset) (hv₀O : v₀.2 ∈ O v₀.1)
    (hc : ∀ i ≤ 11, G.g^[i] c₀ ∈ Lset) (hcreg : ∀ i < 11, G.Reg (G.g^[i] c₀))
    (hdist : G.g^[9] c₀ ≠ G.g^[10] c₀ ∧ G.g^[10] c₀ ≠ G.g^[11] c₀ ∧ G.g^[9] c₀ ≠ G.g^[11] c₀)
    (hD : ∀ j, 9 ≤ j → j ≤ 11 → ∃ y ∈ Lset, G.Reg y ∧ G.g y = G.g^[j] c₀ ∧ y ≠ G.g^[j - 1] c₀) :
    ∃ j, (G.g^[j] c₀).2 ∈ O (G.g^[j] c₀).1 ∧ ∀ i < j, G.Reg (G.g^[i] c₀) := by
  classical
  by_contra hno
  push Not at hno
  set c : ℕ → Comp × ℝ := fun i => G.g^[i] c₀ with hcdef
  have hcO : ∀ i ≤ 11, (c i).2 ∉ O (c i).1 := by
    intro i hi h
    obtain ⟨k, hk, hkr⟩ := hno i h
    exact hkr (hcreg k (by omega))
  obtain ⟨hUfwd, hUO⟩ := core_fwd hG hE hO
  set U := G.core O
  have hmeet := core_meets hG hE hO hLfwd hv₀ hv₀O
  have hcl := hLdense U hUfwd hmeet
  have hEfin := core_finite_compl hO Lset hcl
  set F := hEfin.toFinset with hFdef
  have hmemF : ∀ q, q ∈ F ↔ q ∈ Lset ∧ q.2 ∉ U q.1 := fun q => by
    rw [hFdef, Set.Finite.mem_toFinset]; rfl
  -- the `Λ`-preimage of a leaf outside the core lies outside the core
  have hpreF : ∀ q', q' ∈ Lset → G.Reg q' → G.g q' ∈ F → q' ∈ F := by
    intro q' hq' hr hg
    refine (hmemF q').2 ⟨hq', fun h => ((hmemF _).1 hg).2 (hUfwd.fwd q' h hr)⟩
  have hcF : ∀ i ≤ 11, c i ∈ F := fun i hi =>
    (hmemF _).2 ⟨hc i hi, fun h => hcO i hi (hUO _ h)⟩
  set A := F.filter fun q => G.Reg q
  set B := A.image G.g
  -- every leaf of `F` other than `c₀, c₀′` is in `B`
  have hFB : F ⊆ B ∪ {c₀, c₀'} := by
    intro q hq
    by_cases h0 : q = c₀
    · exact Finset.mem_union_right _ (by simp [h0])
    by_cases h1 : q = c₀'
    · exact Finset.mem_union_right _ (by simp [h1])
    obtain ⟨q', hq'L, hr, hg⟩ := hLpre q ((hmemF q).1 hq).1 h0 h1
    refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨q', ?_, hg⟩)
    exact Finset.mem_filter.2 ⟨hpreF q' hq'L hr (hg ▸ hq), hr⟩
  -- the three doubly covered leaves
  set T : Finset (Comp × ℝ) := {c 9, c 10, c 11}
  have hfib : ∀ j, 9 ≤ j → j ≤ 11 → c j ∈ B ∧ 2 ≤ (A.filter fun a => G.g a = c j).card := by
    intro j hj1 hj2
    obtain ⟨y, hyL, hyr, hyg, hyne⟩ := hD j hj1 hj2
    have hyA : y ∈ A := Finset.mem_filter.2 ⟨hpreF y hyL hyr (hyg ▸ hcF j hj2), hyr⟩
    have hcA : c (j - 1) ∈ A := Finset.mem_filter.2 ⟨hcF (j - 1) (by omega), hcreg _ (by omega)⟩
    have hcg : G.g (c (j - 1)) = c j := by
      simp only [hcdef]
      rw [show G.g (G.g^[j - 1] c₀) = G.g^[j - 1 + 1] c₀ from
        (Function.iterate_succ_apply' _ _ _).symm]
      congr 1; omega
    refine ⟨Finset.mem_image.2 ⟨y, hyA, hyg⟩, ?_⟩
    have hsub : ({y, c (j - 1)} : Finset _) ⊆ A.filter fun a => G.g a = c j := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact Finset.mem_filter.2 ⟨hyA, hyg⟩
      · exact Finset.mem_filter.2 ⟨hcA, hcg⟩
    calc 2 = ({y, c (j - 1)} : Finset _).card := (Finset.card_pair hyne).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hTB : T ⊆ B := by
    intro t ht
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact (hfib 9 le_rfl (by omega)).1
    · exact (hfib 10 (by omega) (by omega)).1
    · exact (hfib 11 (by omega) le_rfl).1
  have hTcard : T.card = 3 := by
    simp only [T]
    rw [Finset.card_insert_of_notMem, Finset.card_pair hdist.2.1]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hdist.1, hdist.2.2⟩
  -- counting
  have hA : A.card = ∑ b ∈ B, (A.filter fun a => G.g a = b).card :=
    Finset.card_eq_sum_card_fiberwise fun a ha => Finset.mem_image_of_mem _ ha
  have hsplit := Finset.sum_sdiff (f := fun b => (A.filter fun a => G.g a = b).card) hTB
  have hge1 : B.card - T.card ≤ ∑ b ∈ B \ T, (A.filter fun a => G.g a = b).card := by
    rw [← Finset.card_sdiff_of_subset hTB]
    calc (B \ T).card = ∑ _b ∈ B \ T, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun b hb => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hb).1
        exact Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, rfl⟩⟩
  have hge2 : 2 * T.card ≤ ∑ b ∈ T, (A.filter fun a => G.g a = b).card := by
    calc 2 * T.card = ∑ _b ∈ T, 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun b hb => by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl
        · exact (hfib 9 le_rfl (by omega)).2
        · exact (hfib 10 (by omega) (by omega)).2
        · exact (hfib 11 (by omega) le_rfl).2
  have hTle : T.card ≤ B.card := Finset.card_le_card hTB
  have hAF : A.card ≤ F.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hFle : F.card ≤ B.card + 2 :=
    (Finset.card_le_card hFB).trans ((Finset.card_union_le _ _).trans
      (by gcongr; exact Finset.card_le_two))
  omega

/-- **Theorem 15.8, the alternative for the leaves**: if (L2) fails for `O`, the
leaf orbit of `c₀` is finite: either (i) some `c_m` is singular (and not in `O`), the earlier ones
regular, or (ii) all `c_j` are regular and `c_{m+q} = c_m` for some `m` and `q ≥ 1`. (The
dynamical consequences stated in Theorem 15.8, and the distinctness of
`c₁, …, c₂₅`, which is `hleaf_distinct` in `LorenzMap/LeafSpace.lean`, are not part of this
statement. This theorem is not used by the final theorem.) -/
theorem finite_orbit_of_not_L2 (hG : G.Good) (hE : G.Expanding) {O : Comp → Set ℝ} (hO : FwdOpen G O)
    (Lset : Set (Comp × ℝ)) (hLfwd : ∀ q ∈ Lset, G.Reg q → G.g q ∈ Lset)
    (hLdense : ∀ U : Comp → Set ℝ, FwdOpen G U → (∃ q ∈ Lset, q.2 ∈ U q.1) →
      ∀ q ∈ Lset, q.2 ∈ closure (U q.1))
    {v₀ : Comp × ℝ} (hv₀ : v₀ ∈ Lset) (hv₀O : v₀.2 ∈ O v₀.1)
    {c₀ : Comp × ℝ} (hc₀ : c₀ ∈ Lset)
    (hfail : ∀ j, (∀ i < j, G.Reg (G.g^[i] c₀)) → (G.g^[j] c₀).2 ∉ O (G.g^[j] c₀).1) :
    (∃ m, (∀ i < m, G.Reg (G.g^[i] c₀)) ∧ ¬ G.Reg (G.g^[m] c₀) ∧
        (G.g^[m] c₀).2 ∉ O (G.g^[m] c₀).1) ∨
      ((∀ i, G.Reg (G.g^[i] c₀)) ∧ ∃ m q, 0 < q ∧ G.g^[m + q] c₀ = G.g^[m] c₀) := by
  classical
  by_cases h : ∀ i, G.Reg (G.g^[i] c₀)
  · right
    refine ⟨h, ?_⟩
    obtain ⟨hUfwd, hUO⟩ := core_fwd hG hE hO
    have hfin := core_finite_compl hO Lset
      (hLdense _ hUfwd (core_meets hG hE hO hLfwd hv₀ hv₀O))
    have hL : ∀ i, G.g^[i] c₀ ∈ Lset := by
      intro i
      induction i with
      | zero => exact hc₀
      | succ i ih => rw [Function.iterate_succ_apply']; exact hLfwd _ ih (h i)
    have hmem : ∀ i, G.g^[i] c₀ ∈ {q ∈ Lset | q.2 ∉ G.core O q.1} := fun i =>
      ⟨hL i, fun hU => hfail i (fun k _ => h k) (hUO _ hU)⟩
    obtain ⟨a, b, hab, heq⟩ := hfin.exists_lt_map_eq_of_forall_mem hmem
    exact ⟨a, b - a, by omega, by rw [show a + (b - a) = b by omega]; exact heq.symm⟩
  · left
    push Not at h
    refine ⟨Nat.find h, fun i hi => ?_, Nat.find_spec h, hfail _ fun i hi => ?_⟩
    · have := Nat.find_min h hi; push Not at this; exact this
    · have := Nat.find_min h hi; push Not at this; exact this

end LeafMap

end LorenzMap
