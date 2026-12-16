/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LorenzMap.Chain
import LorenzMap.Physical
import LorenzMap.FlowApprox

/-!
# Lemma 10.3: Lebesgue-a.e. `x ∈ U` is `F_h`-generic for `μ_h`

From Corollary 8.1 (only the `L¹` convergence of the averages of `𝓛_h^k u` and the
nonnegativity of the limit), Proposition 9.3 (zero–one law), Lemma 4.12 for `F_h`
(`StepSaturatedNull`), the setting of the chain (`ChainSetting`) and Birkhoff's pointwise ergodic
theorem, all stated in `LorenzMap/Chain.lean`, this file proves Section 10 up to
Lemma 10.3:

* the joint laws `ω_k` of `(x_k, p_k)` (`x₀ ~ m`, normalised Lebesgue on `U`, `p₁` chosen from
  `F x₀`) are probability measures carried by `{p on the plaque of x}`; their `x`-marginals are
  `F^k_* m` and their `p`-marginals have densities `𝓛^{k-1} u₁` (`omega_*`, `density_*`;
  Lemma 10.1);
* Prokhorov: the averaged laws have a limit `ω` along a subsequence; its `x`-marginal `μ_h` is
  `F`-invariant (Krylov–Bogolyubov), its `p`-marginal is `Π_h u₁ dA` (Corollary 8.1);
* Lemma 10.2: a plaque-saturated Lebesgue-null set is `μ_h`-null;
* for continuous bounded `g`, the set `A_g` of points of `U` where the `F`-averages of `g`
  converge is invariant, saturated, of full `μ_h`-measure (Birkhoff), hence not null, hence full
  (Proposition 9.3); the limit is a.e. constant (Proposition 9.3 on its level sets),
  equal to `∫ g dμ_h` (dominated convergence);
* a countable family of `g` dense in `C(U)`: a.e. `x ∈ U` is `F`-generic for `μ_h`
  (`ae_generic_of_chain`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace LorenzMap

namespace ChainData

variable (cd : ChainData)

/-- The joint jump: from `(x, p)` with `a = F x`, `b = F p`, to `(a, (j, h_j(b)))` with
probability `θ_j(b)`. -/
def jump (h : ℝ) (a b : E3) : Measure (E3 × cd.St) :=
  ∑ j, ENNReal.ofReal (cd.θ j b) • Measure.dirac (a, (j, cd.proj h j b))

/-- The pairs `(x, p)` with `x ∈ U`, `p ∈ 𝒟′` and `p` on the plaque of `x` at plaque distance
`≤ 2ε`. -/
def carrier (h : ℝ) (U : Set E3) : Set (E3 × cd.St) :=
  {q | q.1 ∈ U ∧ q.2 ∈ cd.Dset ∧ cd.plaque h q.1 (cd.emb q.2)}

/-- The joint law of `(x_{k+1}, p_{k+1})`: `x₀ ~ m`, `x_{k+1} = F x_k`, `p₁` chosen from `F x₀`,
`p_{k+1}` chosen from `F p_k`. -/
def jointLaw (F : E3 → E3) (h : ℝ) (m : Measure E3) : ℕ → Measure (E3 × cd.St)
  | 0 => m.bind fun x => cd.jump h (F x) (F x)
  | k + 1 => (jointLaw F h m k).bind fun q => cd.jump h (F q.1) (F (cd.emb q.2))

variable {cd}

lemma jump_apply {h : ℝ} {a b : E3} {B : Set (E3 × cd.St)} (hB : MeasurableSet B) :
    cd.jump h a b B = ∑ j, ENNReal.ofReal (cd.θ j b) * B.indicator 1 (a, (j, cd.proj h j b)) := by
  simp only [jump, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hB]

lemma stepFrom_apply {h : ℝ} {b : E3} {B : Set cd.St} (hB : MeasurableSet B) :
    cd.stepFrom h b B = ∑ j, ENNReal.ofReal (cd.θ j b) * B.indicator 1 (j, cd.proj h j b) := by
  simp only [stepFrom, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hB]

lemma jump_fst {h : ℝ} {a b : E3} {B : Set E3} (hB : MeasurableSet B) :
    cd.jump h a b (Prod.fst ⁻¹' B) = (∑ j, ENNReal.ofReal (cd.θ j b)) * B.indicator 1 a := by
  rw [jump_apply (measurable_fst hB), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases ha : a ∈ B <;> simp [Set.indicator, ha]

lemma jump_snd {h : ℝ} {a b : E3} {B : Set cd.St} (hB : MeasurableSet B) :
    cd.jump h a b (Prod.snd ⁻¹' B) = cd.stepFrom h b B := by
  rw [jump_apply (measurable_snd hB), stepFrom_apply hB]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : (j, cd.proj h j b) ∈ B <;> simp [Set.indicator, hj]

variable {F : E3 → E3} {h : ℝ} {U : Set E3}

lemma continuous_emb (hS : ChainSetting cd F h U) : Continuous cd.emb :=
  continuous_prod_of_discrete_left.2 fun j => hS.chart_cont j

lemma measurable_jump (hS : ChainSetting cd F h U) {α : Type*} [MeasurableSpace α]
    {a b : α → E3} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun z => cd.jump h (a z) (b z) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp_rw [jump_apply hB]
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (ENNReal.measurable_ofReal.comp ((hS.θ_cont j).measurable.comp hb)).mul
    ((measurable_one.indicator hB).comp
      (ha.prodMk (measurable_const.prodMk ((hS.proj_meas j).comp hb))))

lemma measurable_stepFrom (hS : ChainSetting cd F h U) {α : Type*} [MeasurableSpace α]
    {b : α → E3} (hb : Measurable b) : Measurable fun z => cd.stepFrom h (b z) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp_rw [stepFrom_apply hB]
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (ENNReal.measurable_ofReal.comp ((hS.θ_cont j).measurable.comp hb)).mul
    ((measurable_one.indicator hB).comp
      (measurable_const.prodMk ((hS.proj_meas j).comp hb)))

lemma measurable_step (hS : ChainSetting cd F h U) (hF : Continuous F) :
    Measurable (cd.step F h) :=
  measurable_stepFrom hS (hF.measurable.comp (continuous_emb hS).measurable)

lemma measurable_kernel (hS : ChainSetting cd F h U) (hF : Continuous F) :
    Measurable fun q : E3 × cd.St => cd.jump h (F q.1) (F (cd.emb q.2)) :=
  measurable_jump hS (hF.measurable.comp measurable_fst)
    (hF.measurable.comp ((continuous_emb hS).measurable.comp measurable_snd))

lemma measurableSet_carrier (hS : ChainSetting cd F h U) : MeasurableSet (cd.carrier h U) :=
  hS.carrier_closed.measurableSet

/-- A jump with weights summing to `1`, every possible target in the carrier, is a probability
carried by the carrier. -/
lemma jump_mass (hS : ChainSetting cd F h U) {a b : E3} (hsum : ∑ j, cd.θ j b = 1)
    (hin : ∀ j, cd.θ j b ≠ 0 → (a, (j, cd.proj h j b)) ∈ cd.carrier h U) :
    cd.jump h a b univ = 1 ∧ cd.jump h a b (cd.carrier h U)ᶜ = 0 := by
  constructor
  · rw [jump_apply MeasurableSet.univ]
    simp only [indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hS.θ_nonneg j b, hsum, ENNReal.ofReal_one]
  · rw [jump_apply (measurableSet_carrier hS).compl]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : cd.θ j b = 0
    · simp [hj]
    · simp [Set.indicator, hin j hj]

lemma ae_of_compl_null {α : Type*} [MeasurableSpace α] {ν : Measure α} {S : Set α}
    (h : ν Sᶜ = 0) : ∀ᵐ x ∂ν, x ∈ S := by
  rw [ae_iff]; exact h

lemma jump_mass_first (hS : ChainSetting cd F h U) (hmaps : MapsTo F U U) {x : E3} (hx : x ∈ U) :
    cd.jump h (F x) (F x) univ = 1 ∧ cd.jump h (F x) (F x) (cd.carrier h U)ᶜ = 0 :=
  jump_mass hS (hS.θ_sum x hx) fun j hj =>
    ⟨hmaps hx, (hS.first x hx j hj).1, (hS.first x hx j hj).2⟩

lemma jump_mass_step (hS : ChainSetting cd F h U) (hmaps : MapsTo F U U) {q : E3 × cd.St}
    (hq : q ∈ cd.carrier h U) :
    cd.jump h (F q.1) (F (cd.emb q.2)) univ = 1 ∧
      cd.jump h (F q.1) (F (cd.emb q.2)) (cd.carrier h U)ᶜ = 0 := by
  obtain ⟨hq1, hq2, hq3⟩ := hq
  have he := hS.disc_sub q.2 hq2
  exact jump_mass hS (hS.θ_sum _ he) fun j hj =>
    ⟨hmaps hq1, (hS.first _ he j hj).1, hS.shadow q.1 hq1 q.2 hq2 hq3 j hj⟩

variable {m : Measure E3}

lemma omega_mass (hS : ChainSetting cd F h U) (hF : Continuous F) (hmaps : MapsTo F U U)
    [IsProbabilityMeasure m] (hmU : m Uᶜ = 0) :
    ∀ k, cd.jointLaw F h m k univ = 1 ∧ cd.jointLaw F h m k (cd.carrier h U)ᶜ = 0 := by
  have hae := ae_of_compl_null hmU
  have hKm := measurable_kernel hS hF
  have hJm : Measurable fun x => cd.jump h (F x) (F x) :=
    measurable_jump hS hF.measurable hF.measurable
  intro k
  induction k with
  | zero =>
    simp only [jointLaw]
    rw [Measure.bind_apply MeasurableSet.univ hJm.aemeasurable,
      Measure.bind_apply (measurableSet_carrier hS).compl hJm.aemeasurable]
    constructor
    · rw [lintegral_congr_ae (g := fun _ => 1) (hae.mono fun x hx => (jump_mass_first hS hmaps hx).1)]
      simp
    · rw [lintegral_congr_ae (g := fun _ => 0) (hae.mono fun x hx => (jump_mass_first hS hmaps hx).2)]
      simp
  | succ k ih =>
    have hae' := ae_of_compl_null ih.2
    simp only [jointLaw]
    rw [Measure.bind_apply MeasurableSet.univ hKm.aemeasurable,
      Measure.bind_apply (measurableSet_carrier hS).compl hKm.aemeasurable]
    constructor
    · rw [lintegral_congr_ae (g := fun _ => 1) (hae'.mono fun q hq => (jump_mass_step hS hmaps hq).1)]
      simp [ih.1]
    · rw [lintegral_congr_ae (g := fun _ => 0) (hae'.mono fun q hq => (jump_mass_step hS hmaps hq).2)]
      simp

lemma indicator_comp_eq {α β : Type*} (f : α → β) (B : Set β) :
    (fun x => B.indicator (1 : β → ℝ≥0∞) (f x)) = (f ⁻¹' B).indicator 1 := by
  funext x; by_cases hx : f x ∈ B <;> simp [Set.indicator, hx]

/-- The `x`-marginal of `ω_k` is `F^{k+1}_* m`. -/
lemma omega_fst (hS : ChainSetting cd F h U) (hF : Continuous F) (hmaps : MapsTo F U U)
    [IsProbabilityMeasure m] (hmU : m Uᶜ = 0) :
    ∀ k, (cd.jointLaw F h m k).map Prod.fst = m.map (F^[k + 1]) := by
  have hae := ae_of_compl_null hmU
  have hKm := measurable_kernel hS hF
  have hJm : Measurable fun x => cd.jump h (F x) (F x) :=
    measurable_jump hS hF.measurable hF.measurable
  have hone : ∀ x ∈ U, ∑ j, ENNReal.ofReal (cd.θ j (F x)) = 1 := fun x hx => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hS.θ_nonneg j _, hS.θ_sum x hx,
      ENNReal.ofReal_one]
  intro k
  induction k with
  | zero =>
    ext B hB
    rw [Measure.map_apply measurable_fst hB, Measure.map_apply (hF.measurable.iterate 1) hB]
    simp only [jointLaw]
    rw [Measure.bind_apply (measurable_fst hB) hJm.aemeasurable]
    simp_rw [jump_fst hB]
    rw [lintegral_congr_ae (g := fun x => B.indicator 1 (F x))
      (hae.mono fun x hx => by simp only [hone x hx, one_mul]), indicator_comp_eq,
      lintegral_indicator_one (hF.measurable hB)]
    simp
  | succ k ih =>
    have hae' := ae_of_compl_null ((omega_mass hS hF hmaps hmU k).2)
    ext B hB
    rw [Measure.map_apply measurable_fst hB, Measure.map_apply (hF.measurable.iterate _) hB]
    simp only [jointLaw]
    rw [Measure.bind_apply (measurable_fst hB) hKm.aemeasurable]
    simp_rw [jump_fst hB]
    rw [lintegral_congr_ae (g := fun q => B.indicator 1 (F q.1))
      (hae'.mono fun q hq => by
        simp only [hone _ (hS.disc_sub q.2 hq.2.1), one_mul]),
      indicator_comp_eq (fun q : E3 × cd.St => F q.1),
      lintegral_indicator_one (s := (fun q : E3 × cd.St => F q.1) ⁻¹' B)
        ((hF.measurable.comp measurable_fst) hB)]
    have : (Measure.map Prod.fst (cd.jointLaw F h m k)) (F ⁻¹' B) =
        (Measure.map F^[k + 1] m) (F ⁻¹' B) := by rw [ih]
    rw [Measure.map_apply measurable_fst (hF.measurable hB),
      Measure.map_apply (hF.measurable.iterate _) (hF.measurable hB)] at this
    rw [show (fun q : E3 × cd.St => F q.1) ⁻¹' B = Prod.fst ⁻¹' (F ⁻¹' B) from rfl, this,
      Function.iterate_succ' F (k + 1)]
    rfl

/-- The `p`-marginal of `ω₀` is the law of `p₁`. -/
lemma omega_snd_zero (hS : ChainSetting cd F h U) (hF : Continuous F) :
    (cd.jointLaw F h m 0).map Prod.snd = m.bind fun x => cd.stepFrom h (F x) := by
  have hJm : Measurable fun x => cd.jump h (F x) (F x) :=
    measurable_jump hS hF.measurable hF.measurable
  ext B hB
  rw [Measure.map_apply measurable_snd hB]
  simp only [jointLaw]
  rw [Measure.bind_apply (measurable_snd hB) hJm.aemeasurable,
    Measure.bind_apply hB (measurable_stepFrom hS hF.measurable).aemeasurable]
  simp_rw [jump_snd hB]

/-- The `p`-marginal of `ω_{k+1}` is one chain step of that of `ω_k`. -/
lemma omega_snd_succ (hS : ChainSetting cd F h U) (hF : Continuous F) (k : ℕ) :
    (cd.jointLaw F h m (k + 1)).map Prod.snd =
      ((cd.jointLaw F h m k).map Prod.snd).bind (cd.step F h) := by
  have hKm := measurable_kernel hS hF
  have hst := measurable_step hS hF
  ext B hB
  rw [Measure.map_apply measurable_snd hB]
  simp only [jointLaw]
  rw [Measure.bind_apply (measurable_snd hB) hKm.aemeasurable,
    Measure.bind_apply hB hst.aemeasurable]
  simp_rw [jump_snd hB]
  exact (lintegral_map (f := fun st => cd.step F h st B) ((Measure.measurable_coe hB).comp hst)
    measurable_snd).symm

/-! ### Densities of the `p`-marginals -/

lemma bind_step_ac (hS : ChainSetting cd F h U) (hF : Continuous F) {ν : Measure cd.St}
    (hν : ν ≪ cd.area) : ν.bind (cd.step F h) ≪ cd.area := by
  refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
  rw [Measure.bind_apply hB (measurable_step hS hF).aemeasurable,
    lintegral_congr_ae (g := fun _ => 0) (hν.ae_le (hS.ns_step B hB h0))]
  simp

lemma law1_ac (hS : ChainSetting cd F h U) (hF : Continuous F) (hm : m ≪ volume.restrict U) :
    (m.bind fun x => cd.stepFrom h (F x)) ≪ cd.area := by
  refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
  rw [Measure.bind_apply hB (measurable_stepFrom hS hF.measurable).aemeasurable,
    lintegral_congr_ae (g := fun _ => 0) (hm.ae_le (hS.ns_first B hB h0))]
  simp

lemma measurable_transfer (v : cd.St → ℝ) : Measurable (cd.transfer F h v) :=
  ((Measure.measurable_rnDeriv _ _).ennreal_toReal).sub
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal)

lemma withDensity_toReal_rnDeriv (ν : Measure cd.St) [IsFiniteMeasure ν] (hν : ν ≪ cd.area) :
    cd.area.withDensity (fun s => ENNReal.ofReal ((ν.rnDeriv cd.area s).toReal)) = ν := by
  rw [withDensity_congr_ae ((Measure.rnDeriv_lt_top ν cd.area).mono fun s hs =>
    ENNReal.ofReal_toReal hs.ne)]
  exact Measure.withDensity_rnDeriv_eq ν cd.area hν

lemma transfer_ae {v : cd.St → ℝ} (hv : 0 ≤ᵐ[cd.area] v) :
    cd.transfer F h v =ᵐ[cd.area] fun st =>
      (((cd.area.withDensity fun s => ENNReal.ofReal (v s)).bind (cd.step F h)).rnDeriv
        cd.area st).toReal := by
  have h0 : (cd.area.withDensity fun s => ENNReal.ofReal (-v s)) = 0 := by
    rw [withDensity_congr_ae (g := 0) (hv.mono fun s hs => by
      simp only [Pi.zero_apply] at hs ⊢
      exact ENNReal.ofReal_eq_zero.2 (by linarith))]
    exact withDensity_zero
  filter_upwards [Measure.rnDeriv_zero cd.area] with st hst
  simp only [ChainData.transfer, h0, Measure.bind_zero_left, hst, Pi.zero_apply,
    ENNReal.toReal_zero, sub_zero]

/-- The density `u₁` of the law of `p₁`. -/
def u1 (cd : ChainData) (F : E3 → E3) (h : ℝ) (m : Measure E3) : cd.St → ℝ :=
  fun s => (((cd.jointLaw F h m 0).map Prod.snd).rnDeriv cd.area s).toReal

/-- The law of `p_{k+1}` has density `𝓛^k u₁`. -/
lemma density (hS : ChainSetting cd F h U) (hF : Continuous F) (hmaps : MapsTo F U U)
    [IsProbabilityMeasure m] (hmU : m Uᶜ = 0) (hm : m ≪ volume.restrict U) :
    ∀ k, (cd.jointLaw F h m k).map Prod.snd =
        cd.area.withDensity (fun s => ENNReal.ofReal ((cd.transfer F h)^[k] (u1 cd F h m) s)) ∧
      0 ≤ᵐ[cd.area] (cd.transfer F h)^[k] (u1 cd F h m) ∧
      Measurable ((cd.transfer F h)^[k] (u1 cd F h m)) := by
  have hprob : ∀ k, IsProbabilityMeasure ((cd.jointLaw F h m k).map Prod.snd) := fun k => by
    haveI : IsProbabilityMeasure (cd.jointLaw F h m k) := ⟨(omega_mass hS hF hmaps hmU k).1⟩
    exact Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  intro k
  induction k with
  | zero =>
    have hac : (cd.jointLaw F h m 0).map Prod.snd ≪ cd.area := by
      rw [omega_snd_zero hS hF]; exact law1_ac hS hF hm
    haveI := hprob 0
    refine ⟨(withDensity_toReal_rnDeriv _ hac).symm, ?_, ?_⟩
    · exact Eventually.of_forall fun s => ENNReal.toReal_nonneg
    · exact (Measure.measurable_rnDeriv _ _).ennreal_toReal
  | succ k ih =>
    obtain ⟨heq, hnn, _⟩ := ih
    set v := (cd.transfer F h)^[k] (u1 cd F h m)
    have hsucc : (cd.jointLaw F h m (k + 1)).map Prod.snd =
        (cd.area.withDensity fun s => ENNReal.ofReal (v s)).bind (cd.step F h) := by
      rw [omega_snd_succ hS hF, heq]
    have hac : (cd.jointLaw F h m (k + 1)).map Prod.snd ≪ cd.area := by
      rw [hsucc]; exact bind_step_ac hS hF (withDensity_absolutelyContinuous _ _)
    haveI := hprob (k + 1)
    have hv : (cd.transfer F h)^[k + 1] (u1 cd F h m) = cd.transfer F h v :=
      Function.iterate_succ_apply' _ _ _
    have htr := transfer_ae (F := F) (h := h) hnn
    rw [← hsucc] at htr
    refine ⟨?_, ?_, ?_⟩
    · rw [hv, withDensity_congr_ae (htr.mono fun s hs => by rw [hs]),
        withDensity_toReal_rnDeriv _ hac]
    · rw [hv]; exact htr.mono fun s hs => by rw [hs]; exact ENNReal.toReal_nonneg
    · rw [hv]; exact measurable_transfer v

lemma integral_withDensity_ofReal {v : cd.St → ℝ} (hvm : Measurable v) (hv : 0 ≤ᵐ[cd.area] v)
    (f : cd.St → ℝ) :
    ∫ s, f s ∂(cd.area.withDensity fun s => ENNReal.ofReal (v s)) = ∫ s, v s * f s ∂cd.area := by
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun s => ENNReal.ofReal (v s))
    (ENNReal.measurable_ofReal.comp hvm) (Eventually.of_forall fun s => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (hv.mono fun s hs => ?_)
  simp only [Pi.zero_apply] at hs
  simp only [ENNReal.toReal_ofReal hs, smul_eq_mul]

lemma integrable_density (hS : ChainSetting cd F h U) (hF : Continuous F) (hmaps : MapsTo F U U)
    [IsProbabilityMeasure m] (hmU : m Uᶜ = 0) (hm : m ≪ volume.restrict U) (k : ℕ) :
    Integrable ((cd.transfer F h)^[k] (u1 cd F h m)) cd.area := by
  obtain ⟨heq, hnn, hmeas⟩ := density hS hF hmaps hmU hm k
  refine ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2 ?_⟩
  haveI : IsProbabilityMeasure (cd.jointLaw F h m k) := ⟨(omega_mass hS hF hmaps hmU k).1⟩
  have h1 : ((cd.jointLaw F h m k).map Prod.snd) univ = 1 :=
    (Measure.isProbabilityMeasure_map measurable_snd.aemeasurable).measure_univ
  rw [heq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  rw [h1]; exact ENNReal.one_lt_top

end ChainData

/-! ### Birkhoff averages: elementary facts -/

lemma birkhoffAverage_eq (F : E3 → E3) (g : E3 → ℝ) (n : ℕ) (x : E3) :
    birkhoffAverage ℝ F g n x = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (F^[k] x) := by
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]

lemma measurable_birkhoffAverage {F : E3 → E3} (hF : Measurable F) (g : E3 →ᵇ ℝ) (n : ℕ) :
    Measurable (birkhoffAverage ℝ F g n) := by
  have : birkhoffAverage ℝ F g n = fun x => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (F^[k] x) :=
    funext (birkhoffAverage_eq F g n)
  rw [this]
  exact (Finset.measurable_sum _ fun k _ =>
    g.continuous.measurable.comp (hF.iterate k)).const_mul _

lemma abs_birkhoffAverage_sub_le {F : E3 → E3} {g d : E3 → ℝ} {x : E3} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ k, |g (F^[k] x) - d (F^[k] x)| ≤ δ) (n : ℕ) :
    |birkhoffAverage ℝ F g n x - birkhoffAverage ℝ F d n x| ≤ δ := by
  rw [birkhoffAverage_eq, birkhoffAverage_eq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_inv, Nat.abs_cast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hδ]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    calc (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, (g (F^[k] x) - d (F^[k] x))|
        ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, δ := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => h k)
      _ = δ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

lemma abs_birkhoffAverage_le (F : E3 → E3) (g : E3 →ᵇ ℝ) (n : ℕ) (x : E3) :
    |birkhoffAverage ℝ F g n x| ≤ ‖g‖ := by
  have := abs_birkhoffAverage_sub_le (F := F) (g := g) (d := fun _ => 0) (x := x) (norm_nonneg g)
    (fun k => by rw [sub_zero, ← Real.norm_eq_abs]; exact g.norm_coe_le_norm _) n
  have h0 : birkhoffAverage ℝ F (fun _ : E3 => (0 : ℝ)) n x = 0 := by
    rw [birkhoffAverage_eq]; simp
  rwa [h0, sub_zero] at this

lemma tendsto_birkhoffAverage_shift (F : E3 → E3) (g : E3 →ᵇ ℝ) (x : E3) :
    Tendsto (fun n => birkhoffAverage ℝ F g n (F x) - birkhoffAverage ℝ F g n x) atTop (𝓝 0) := by
  simp_rw [birkhoffAverage_apply_sub_birkhoffAverage, smul_eq_mul]
  refine squeeze_zero_norm (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat (2 * ‖g‖))
  rw [norm_mul, norm_inv, Real.norm_natCast, div_eq_inv_mul]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  linarith [g.norm_coe_le_norm (F^[n] x), g.norm_coe_le_norm x]

lemma tendsto_birkhoffAverage_sub {F : E3 → E3} {g : E3 → ℝ} {x y : E3}
    (hd : Tendsto (fun k => g (F^[k] y) - g (F^[k] x)) atTop (𝓝 0)) :
    Tendsto (fun n => birkhoffAverage ℝ F g n y - birkhoffAverage ℝ F g n x) atTop (𝓝 0) := by
  refine hd.cesaro.congr fun n => ?_
  rw [birkhoffAverage_eq, birkhoffAverage_eq, ← mul_sub, ← Finset.sum_sub_distrib]

/-- `avg_{g ∘ F} = avg_g ∘ F`. -/
lemma birkhoffAverage_compContinuous {F : E3 → E3} (hF : Continuous F) (g : E3 →ᵇ ℝ) (n : ℕ)
    (x : E3) :
    birkhoffAverage ℝ F (g.compContinuous ⟨F, hF⟩) n x = birkhoffAverage ℝ F g n (F x) := by
  rw [birkhoffAverage_eq, birkhoffAverage_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
  rw [← Function.iterate_succ_apply' F k x, Function.iterate_succ_apply]

/-- A countable family of bounded continuous functions whose restrictions to the compact `U` are
dense in `C(U)`. -/
lemma exists_countable_dense {U : Set E3} (hU : IsCompact U) :
    ∃ D : Set (E3 →ᵇ ℝ), D.Countable ∧
      ∀ g : E3 →ᵇ ℝ, ∀ ε > (0 : ℝ), ∃ d ∈ D, ∀ x ∈ U, |g x - d x| < ε := by
  haveI := isCompact_iff_compactSpace.mp hU
  set R : (E3 →ᵇ ℝ) → C(U, ℝ) := fun g => ⟨fun x => g x, g.continuous.comp continuous_subtype_val⟩
  obtain ⟨t, htS, htc, hSt⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (range R)).exists_countable_dense_subset
  have hpre : ∀ r : t, ∃ g, R g = r := fun r => htS r.2
  choose pre hpre using hpre
  haveI := htc.to_subtype
  refine ⟨range pre, countable_range _, fun g ε hε => ?_⟩
  obtain ⟨r, hrt, hr⟩ := Metric.mem_closure_iff.1 (hSt ⟨g, rfl⟩) ε hε
  refine ⟨pre ⟨r, hrt⟩, mem_range_self _, fun x hx => ?_⟩
  have h1 := ContinuousMap.dist_apply_le_dist (f := R g) (g := R (pre ⟨r, hrt⟩)) ⟨x, hx⟩
  rw [← Real.dist_eq]
  calc dist (g x) (pre ⟨r, hrt⟩ x) = dist ((R g) ⟨x, hx⟩) ((R (pre ⟨r, hrt⟩)) ⟨x, hx⟩) := rfl
    _ ≤ dist (R g) (R (pre ⟨r, hrt⟩)) := h1
    _ = dist (R g) r := by rw [hpre]
    _ < ε := hr


/-! ### The set `A_g` (proof of Lemma 10.3) -/

/-- **The argument of Lemma 10.3.** Let `μ_h` be an `F`-invariant probability carried by
`U`, for which plaque-saturated Lebesgue-null sets are null (Lemma 10.2), and whose integrals
are the limits, along a subsequence, of the averaged `x`-laws `∫ avg_{n+1} g (F x) dm`. Then for
every bounded continuous `g`, the `F`-averages of `g` converge to `∫ g dμ_h` at Lebesgue-a.e. point
of `U`: `A_g` is invariant and saturated, of full `μ_h`-measure (Birkhoff), so not null
(Lemma 10.2), so full (Proposition 9.3); the limit is a.e. constant (Proposition 9.3 on its level sets); the constant is `∫ g dμ_h` by dominated convergence. -/
lemma ae_tendsto_of_zero_one (cd : ChainData) {F : E3 → E3} {h : ℝ} (hF : Continuous F)
    {U : Set E3} (hUc : IsCompact U) (hUpos : 0 < volume U) (hmaps : MapsTo F U U)
    (hcontract : ∀ x ∈ U, ∀ y ∈ U, cd.plaque h x y →
      Tendsto (fun k => dist (F^[k] x) (F^[k] y)) atTop (𝓝 0))
    (hZero : ∀ A : Set E3, MeasurableSet A → cd.Saturated h U A → (∀ x ∈ U, x ∈ A ↔ F x ∈ A) →
      volume A = 0 ∨ volume A = volume U)
    (hB : BirkhoffPointwise)
    (μh : ProbabilityMeasure E3) (hinv : IsInvariant F μh) (hμU : (μh : Measure E3) U = 1)
    (hstar : ∀ A : Set E3, MeasurableSet A → cd.Saturated h U A → volume A = 0 →
      (μh : Measure E3) A = 0)
    (m : Measure E3) [IsProbabilityMeasure m] (hm : m ≪ volume.restrict U)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hlim : ∀ g : E3 →ᵇ ℝ, Tendsto (fun i => ∫ x, birkhoffAverage ℝ F g (ψ i + 1) (F x) ∂m)
      atTop (𝓝 (∫ y, g y ∂(μh : Measure E3)))) (g : E3 →ᵇ ℝ) :
    ∀ᵐ x ∂(volume.restrict U),
      Tendsto (fun n => birkhoffAverage ℝ F g n x) atTop (𝓝 (∫ y, g y ∂(μh : Measure E3))) := by
  have hUm : MeasurableSet U := hUc.isClosed.measurableSet
  have hUfin : volume U ≠ ⊤ := hUc.measure_lt_top.ne
  have hmeas : ∀ n, Measurable (birkhoffAverage ℝ F (⇑g) n) :=
    measurable_birkhoffAverage hF.measurable g
  -- points on one plaque have asymptotic averages
  have hgU : ∀ x ∈ U, ∀ y ∈ U, cd.plaque h x y →
      Tendsto (fun n => birkhoffAverage ℝ F g n y - birkhoffAverage ℝ F g n x) atTop (𝓝 0) := by
    intro x hx y hy hxy
    apply tendsto_birkhoffAverage_sub
    have huc := Metric.uniformContinuousOn_iff.1
      (hUc.uniformContinuousOn_of_continuous g.continuous.continuousOn)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := huc ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hcontract x hx y hy hxy) δ hδ
    refine ⟨N, fun k hk => ?_⟩
    have h1 : dist (F^[k] y) (F^[k] x) < δ := by
      have := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at this
      rwa [dist_comm]
    have h2 := hδ' _ (hmaps.iterate k hy) _ (hmaps.iterate k hx) h1
    rwa [Real.dist_eq, sub_zero, ← Real.dist_eq]
  have hshift : ∀ x L, Tendsto (fun n => birkhoffAverage ℝ F g n x) atTop (𝓝 L) ↔
      Tendsto (fun n => birkhoffAverage ℝ F g n (F x)) atTop (𝓝 L) := by
    intro x L
    have hs := tendsto_birkhoffAverage_shift F g x
    constructor
    · intro hL; simpa using hs.add hL
    · intro hL; simpa using hL.sub hs
  have hpl : ∀ x ∈ U, ∀ y ∈ U, cd.plaque h x y → ∀ L,
      Tendsto (fun n => birkhoffAverage ℝ F g n x) atTop (𝓝 L) →
      Tendsto (fun n => birkhoffAverage ℝ F g n y) atTop (𝓝 L) := by
    intro x hx y hy hxy L hL
    simpa using (hgU x hx y hy hxy).add hL
  -- the set `A_g`
  set A := U ∩ {x | ∃ L, Tendsto (fun n => birkhoffAverage ℝ F g n x) atTop (𝓝 L)} with hA
  have hAm : MeasurableSet A := hUm.inter (measurableSet_exists_tendsto hmeas)
  have hAsat : cd.Saturated h U A := ⟨inter_subset_left, fun x hx y hy hxy =>
    ⟨hy, hx.2.elim fun L hL => ⟨L, hpl x hx.1 y hy hxy L hL⟩⟩⟩
  have hAinv : ∀ x ∈ U, x ∈ A ↔ F x ∈ A := fun x hx =>
    ⟨fun h' => ⟨hmaps hx, h'.2.elim fun L hL => ⟨L, (hshift x L).1 hL⟩⟩,
     fun h' => ⟨hx, h'.2.elim fun L hL => ⟨L, (hshift x L).2 hL⟩⟩⟩
  -- `μ_h(A_g) = 1` by Birkhoff
  have hμUc : (μh : Measure E3) Uᶜ = 0 := by
    rw [measure_compl hUm (measure_ne_top _ _), hμU, measure_univ, tsub_self]
  have hμA : (μh : Measure E3) Aᶜ = 0 := by
    have h1 := hB F μh hF.measurable hinv g
    have h2 := ChainData.ae_of_compl_null hμUc
    exact ae_iff.1 ((h2.and h1).mono fun x hx => hx)
  -- so `A_g` is not null, so it is full
  have hAvol : volume A = volume U := by
    rcases hZero A hAm hAsat hAinv with h0 | h1
    · exfalso
      have hu := measure_union_null (hstar A hAm hAsat h0) hμA
      rw [union_compl_self, measure_univ] at hu
      exact one_ne_zero hu
    · exact h1
  have hfull : ∀ B : Set E3, MeasurableSet B → B ⊆ U → volume B = volume U →
      ∀ᵐ x ∂(volume.restrict U), x ∈ B := by
    intro B hBm hBU hBv
    have hUB : volume (U \ B) = 0 := by
      rw [measure_sdiff hBU hBm.nullMeasurableSet
        (ne_top_of_le_ne_top hUfin (measure_mono hBU)), hBv, tsub_self]
    rw [ae_restrict_iff' hUm, ae_iff]
    refine measure_mono_null ?_ hUB
    intro x hx
    simp only [mem_setOf_eq, Classical.not_imp] at hx
    exact hx
  have haeA := hfull A hAm inter_subset_left hAvol
  -- the limit function and its level sets
  set gl : E3 → ℝ := fun x => limUnder atTop (fun n => birkhoffAverage ℝ F g n x) with hgl
  have hglm : Measurable gl :=
    (StronglyMeasurable.limUnder fun n => (hmeas n).stronglyMeasurable).measurable
  have hglt : ∀ x ∈ A, Tendsto (fun n => birkhoffAverage ℝ F g n x) atTop (𝓝 (gl x)) :=
    fun x hx => tendsto_nhds_limUnder hx.2
  have hglF : ∀ x ∈ A, gl (F x) = gl x := fun x hx =>
    ((hshift x (gl x)).1 (hglt x hx)).limUnder_eq
  have hglP : ∀ x ∈ A, ∀ y ∈ U, cd.plaque h x y → gl y = gl x := fun x hx y hy hxy =>
    (hpl x hx.1 y hy hxy _ (hglt x hx)).limUnder_eq
  set Bt : ℚ → Set E3 := fun t => A ∩ {x | gl x ≤ (t : ℝ)} with hBt
  have hBm : ∀ t, MeasurableSet (Bt t) := fun t =>
    hAm.inter (measurableSet_le hglm measurable_const)
  have hBsat : ∀ t, cd.Saturated h U (Bt t) := fun t =>
    ⟨inter_subset_left.trans inter_subset_left, fun x hx y hy hxy =>
      ⟨hAsat.2 x hx.1 y hy hxy, by
        show gl y ≤ t
        rw [hglP x hx.1 y hy hxy]; exact hx.2⟩⟩
  have hBinv : ∀ t, ∀ x ∈ U, x ∈ Bt t ↔ F x ∈ Bt t := fun t x hx =>
    ⟨fun h' => ⟨(hAinv x hx).1 h'.1, by
        show gl (F x) ≤ t
        rw [hglF x h'.1]; exact h'.2⟩,
     fun h' => by
      have hxA := (hAinv x hx).2 h'.1
      exact ⟨hxA, by
        show gl x ≤ t
        rw [← hglF x hxA]; exact h'.2⟩⟩
  have hzo : ∀ t, volume (Bt t) = 0 ∨ volume (Bt t) = volume U := fun t =>
    hZero _ (hBm t) (hBsat t) (hBinv t)
  have hae_t : ∀ t : ℚ, ∀ᵐ x ∂(volume.restrict U),
      (volume (Bt t) = 0 → x ∉ Bt t) ∧ (volume (Bt t) = volume U → x ∈ Bt t) := by
    intro t
    have h1 : ∀ᵐ x ∂(volume.restrict U), volume (Bt t) = 0 → x ∉ Bt t := by
      by_cases h0 : volume (Bt t) = 0
      · have : volume.restrict U (Bt t) = 0 :=
          nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans h0.le)
        exact (measure_eq_zero_iff_ae_notMem.1 this).mono fun x hx _ => hx
      · exact Eventually.of_forall fun x h' => absurd h' h0
    have h2 : ∀ᵐ x ∂(volume.restrict U), volume (Bt t) = volume U → x ∈ Bt t := by
      by_cases hf : volume (Bt t) = volume U
      · exact (hfull _ (hBm t) (hBsat t).1 hf).mono fun x hx _ => hx
      · exact Eventually.of_forall fun x h' => absurd h' hf
    exact h1.and h2
  set Good : E3 → Prop := fun x => x ∈ A ∧ ∀ t : ℚ,
    (volume (Bt t) = 0 → x ∉ Bt t) ∧ (volume (Bt t) = volume U → x ∈ Bt t) with hGood
  have haeG : ∀ᵐ x ∂(volume.restrict U), Good x := haeA.and (ae_all_iff.2 hae_t)
  have hle : ∀ x y, Good x → Good y → gl x ≤ gl y := by
    intro x y hx hy
    by_contra hlt
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (not_le.1 hlt)
    have hyB : y ∈ Bt t := ⟨hy.1, ht1.le⟩
    have hne : volume (Bt t) ≠ 0 := fun h0 => (hy.2 t).1 h0 hyB
    have hxB := (hx.2 t).2 ((hzo t).resolve_left hne)
    exact absurd hxB.2 (not_le.2 ht2)
  haveI : (ae (volume.restrict U)).NeBot := ae_restrict_neBot.2 hUpos.ne'
  obtain ⟨x₀, hx₀⟩ := haeG.exists
  set c := gl x₀ with hc
  have hgc : ∀ x, Good x → gl x = c := fun x hx => le_antisymm (hle x x₀ hx hx₀) (hle x₀ x hx₀ hx)
  -- the constant is `∫ g dμ_h`
  have hconv_m : ∀ᵐ x ∂m, Tendsto (fun n => birkhoffAverage ℝ F g (n + 1) (F x)) atTop (𝓝 c) := by
    filter_upwards [hm.ae_le haeG] with x hx
    have hFx : Tendsto (fun n => birkhoffAverage ℝ F g n (F x)) atTop (𝓝 c) := by
      rw [← hgc x hx]; exact (hshift x _).1 (hglt x hx.1)
    exact hFx.comp (tendsto_add_atTop_nat 1)
  have hDCT : Tendsto (fun n => ∫ x, birkhoffAverage ℝ F g (n + 1) (F x) ∂m) atTop
      (𝓝 (∫ _x, c ∂m)) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
      (fun n => ((hmeas (n + 1)).comp hF.measurable).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact abs_birkhoffAverage_le F g _ _) hconv_m
  have hcI : c = ∫ y, g y ∂(μh : Measure E3) := by
    have h1 := hDCT.comp hψ.tendsto_atTop
    have h2 : ∫ _x, c ∂m = c := by simp
    rw [h2] at h1
    exact tendsto_nhds_unique h1 (hlim g)
  filter_upwards [haeG] with x hx
  rw [← hcI, ← hgc x hx]
  exact hglt x hx.1


/-! ### The averaged laws and the main theorem -/

namespace ChainData

/-- The averaged joint law `(1/(n+1)) Σ_{k ≤ n} ω_k`. -/
def avgLaw (cd : ChainData) (F : E3 → E3) (h : ℝ) (m : Measure E3) (n : ℕ) :
    Measure (E3 × cd.St) :=
  ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (n + 1), cd.jointLaw F h m k

variable {cd : ChainData} {F : E3 → E3} {h : ℝ} {U : Set E3} {m : Measure E3}

lemma avgLaw_apply (n : ℕ) (B : Set (E3 × cd.St)) :
    cd.avgLaw F h m n B = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (n + 1), cd.jointLaw F h m k B := by
  simp only [avgLaw, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]

lemma avgLaw_mass (hS : ChainSetting cd F h U) (hF : Continuous F) (hmaps : MapsTo F U U)
    [IsProbabilityMeasure m] (hmU : m Uᶜ = 0) (n : ℕ) :
    cd.avgLaw F h m n univ = 1 ∧ cd.avgLaw F h m n (cd.carrier h U)ᶜ = 0 := by
  have hmass := omega_mass hS hF hmaps hmU
  constructor
  · rw [avgLaw_apply, Finset.sum_congr rfl fun k _ => (hmass k).1]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [ENNReal.inv_mul_cancel] <;> simp
  · rw [avgLaw_apply, Finset.sum_congr rfl fun k _ => (hmass k).2]
    simp

lemma integral_avgLaw (hS : ChainSetting cd F h U) (hF : Continuous F) (hmaps : MapsTo F U U)
    [IsProbabilityMeasure m] (hmU : m Uᶜ = 0) (n : ℕ) (f : (E3 × cd.St) →ᵇ ℝ) :
    ∫ q, f q ∂(cd.avgLaw F h m n) =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ∫ q, f q ∂(cd.jointLaw F h m k) := by
  have hmass := omega_mass hS hF hmaps hmU
  rw [avgLaw, integral_smul_measure, integral_finsetSum_measure fun k _ => by
    haveI : IsProbabilityMeasure (cd.jointLaw F h m k) := ⟨(hmass k).1⟩
    exact f.integrable _]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

end ChainData

open ChainData in
/-- **Lemma 10.3, with Lemma 10.1 and Lemma 10.2** (Lebesgue-a.e. `x ∈ U` is
`F`-generic for one probability measure), for one map `F` with the chain on discs in its setting,
from Corollary 8.1 (only: `L¹` convergence of the averages of `𝓛^k u` to a nonnegative limit,
for `u ≥ 0`), Proposition 9.3, Lemma 4.12 and Birkhoff's theorem. -/
theorem ae_generic_of_chain (cd : ChainData) {F : E3 → E3} {h : ℝ} {U : Set E3}
    (hS : ChainSetting cd F h U) (hF : Continuous F) (hmaps : MapsTo F U U)
    (hUc : IsCompact U) (hUpos : 0 < volume U)
    (hCes : ∀ u : cd.St → ℝ, Integrable u cd.area → 0 ≤ᵐ[cd.area] u →
      ∃ Pu : cd.St → ℝ, Integrable Pu cd.area ∧
        Tendsto (fun M : ℕ => ∫⁻ st, ‖(M : ℝ)⁻¹ *
            ∑ k ∈ Finset.range M, (cd.transfer F h)^[k] u st - Pu st‖ₑ ∂cd.area)
          atTop (𝓝 0) ∧
        0 ≤ᵐ[cd.area] Pu)
    (hZero : ∀ A : Set E3, MeasurableSet A → cd.Saturated h U A → (∀ x ∈ U, x ∈ A ↔ F x ∈ A) →
      volume A = 0 ∨ volume A = volume U)
    (hSatN : ∀ A : Set E3, MeasurableSet A → cd.Saturated h U A → volume A = 0 →
      cd.area {st | cd.emb st ∈ A} = 0)
    (hB : BirkhoffPointwise) :
    ∃ ν : ProbabilityMeasure E3, ∀ᵐ x ∂(volume.restrict U), x ∈ basin F ν := by
  have hUm : MeasurableSet U := hUc.isClosed.measurableSet
  have hUfin : volume U ≠ ⊤ := hUc.measure_lt_top.ne
  -- `m`: normalised Lebesgue measure on `U`
  set m : Measure E3 := (volume U)⁻¹ • volume.restrict U with hmdef
  haveI hmprob : IsProbabilityMeasure m := ⟨by
    rw [hmdef, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hUpos.ne' hUfin]⟩
  have hmU : m Uᶜ = 0 := by
    rw [hmdef, Measure.smul_apply, Measure.restrict_apply hUm.compl, compl_inter_self,
      measure_empty, smul_zero]
  have hm : m ≪ volume.restrict U := Measure.smul_absolutelyContinuous
  have hmass := omega_mass hS hF hmaps hmU
  have hCm := measurableSet_carrier hS
  -- the averaged laws, as probability measures
  set P : ℕ → ProbabilityMeasure (E3 × cd.St) := fun n =>
    ⟨cd.avgLaw F h m n, ⟨(avgLaw_mass hS hF hmaps hmU n).1⟩⟩ with hPdef
  have hPC : ∀ n, (P n : Measure (E3 × cd.St)) (cd.carrier h U)ᶜ = 0 := fun n =>
    (avgLaw_mass hS hF hmaps hmU n).2
  -- Prokhorov
  have hDset : cd.Dset = ⋃ j, ({j} : Set (Fin cd.J)) ×ˢ cd.Dp j := by
    ext ⟨j, p⟩; simp [ChainData.Dset]
  have hDc : IsCompact cd.Dset := by
    rw [hDset]; exact isCompact_iUnion fun j => isCompact_singleton.prod (hS.Dp_compact j)
  have hCK : cd.carrier h U ⊆ U ×ˢ cd.Dset := fun q hq => ⟨hq.1, hq.2.1⟩
  have htight : IsTightMeasureSet
      {((Q : ProbabilityMeasure (E3 × cd.St)) : Measure (E3 × cd.St)) | Q ∈ range P} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨U ×ˢ cd.Dset, hUc.prod hDc, ?_⟩
    rintro _ ⟨Q, ⟨n, rfl⟩, rfl⟩
    exact (measure_mono_null (compl_subset_compl.2 hCK) (hPC n)).le.trans zero_le
  obtain ⟨ω, -, ψ, hψ, hωlim⟩ := (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  -- `ω` is carried by the pairs `(x, p)` with `p` on the plaque of `x`
  have hωC : (ω : Measure (E3 × cd.St)) (cd.carrier h U)ᶜ = 0 := by
    have hle := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hωlim hS.carrier_closed
    have h1 : ∀ i, ((P ∘ ψ) i : Measure (E3 × cd.St)) (cd.carrier h U) = 1 := fun i =>
      (prob_compl_eq_zero_iff hCm).1 (hPC (ψ i))
    have hle' : (1 : ℝ≥0∞) ≤ (ω : Measure (E3 × cd.St)) (cd.carrier h U) :=
      calc (1 : ℝ≥0∞) = limsup (fun _ : ℕ => (1 : ℝ≥0∞)) atTop := by rw [limsup_const]
        _ = limsup (fun i => ((P ∘ ψ) i : Measure (E3 × cd.St)) (cd.carrier h U)) atTop := by
          congr 1; funext i; exact (h1 i).symm
        _ ≤ _ := hle
    exact (prob_compl_eq_zero_iff hCm).2 (le_antisymm prob_le_one hle')
  -- `μ_h`: the `x`-marginal of `ω`
  set μh : ProbabilityMeasure E3 := ω.map continuous_fst.aemeasurable with hμhdef
  have hμh_coe : (μh : Measure E3) = (ω : Measure (E3 × cd.St)).map Prod.fst :=
    ProbabilityMeasure.toMeasure_map _ _
  have hμU : (μh : Measure E3) U = 1 := by
    rw [hμh_coe, Measure.map_apply measurable_fst hUm]
    refine le_antisymm prob_le_one ?_
    rw [← (prob_compl_eq_zero_iff hCm).1 hωC]
    exact measure_mono fun q hq => hq.1
  have hμUc : (μh : Measure E3) Uᶜ = 0 := by
    rw [measure_compl hUm (measure_ne_top _ _), hμU, measure_univ, tsub_self]
  -- the `x`-marginals of the averaged laws: `∫ g = ∫ avg_{n+1} g (F x) dm`
  have hxint : ∀ (g : E3 →ᵇ ℝ) (n : ℕ),
      ∫ y, g y ∂((P n).map continuous_fst.aemeasurable : Measure E3) =
        ∫ x, birkhoffAverage ℝ F g (n + 1) (F x) ∂m := by
    intro g n
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map continuous_fst.aemeasurable g.continuous.aestronglyMeasurable]
    change ∫ q, g q.1 ∂(cd.avgLaw F h m n) = _
    have hav := integral_avgLaw hS hF hmaps hmU n (g.compContinuous ⟨Prod.fst, continuous_fst⟩)
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at hav
    rw [hav]
    have hk : ∀ k, ∫ q, g q.1 ∂(cd.jointLaw F h m k) = ∫ x, g (F^[k + 1] x) ∂m := fun k => by
      rw [← integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable,
        omega_fst hS hF hmaps hmU k,
        integral_map (hF.measurable.iterate _).aemeasurable g.continuous.aestronglyMeasurable]
    simp_rw [hk]
    rw [← integral_finsetSum _ fun k _ => (show Integrable (fun x => g (F^[k + 1] x)) m from
      (g.compContinuous ⟨F^[k + 1], hF.iterate (k + 1)⟩).integrable m), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [birkhoffAverage_eq]
    congr 1
  have hxconv : ∀ g : E3 →ᵇ ℝ, Tendsto (fun i => ∫ x, birkhoffAverage ℝ F g (ψ i + 1) (F x) ∂m)
      atTop (𝓝 (∫ y, g y ∂(μh : Measure E3))) := by
    intro g
    have h1 := ((ProbabilityMeasure.continuous_map continuous_fst).tendsto ω).comp hωlim
    have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h1 g
    exact h2.congr fun i => hxint g (ψ i)
  -- Krylov–Bogolyubov: `μ_h` is `F`-invariant
  have hinv : IsInvariant F μh := by
    unfold IsInvariant
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [integral_map hF.aemeasurable g.continuous.aestronglyMeasurable]
    set gF : E3 →ᵇ ℝ := g.compContinuous ⟨F, hF⟩
    have hint : ∀ (f : E3 →ᵇ ℝ) n, Integrable (fun x => birkhoffAverage ℝ F f n (F x)) m :=
      fun f n => Integrable.of_bound
        ((measurable_birkhoffAverage hF.measurable f n).comp hF.measurable).aestronglyMeasurable
        ‖f‖ (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]; exact abs_birkhoffAverage_le F f n _)
    have hdiff : Tendsto (fun n => ∫ x, birkhoffAverage ℝ F gF (n + 1) (F x) ∂m -
        ∫ x, birkhoffAverage ℝ F g (n + 1) (F x) ∂m) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_)
        ((tendsto_const_div_atTop_nhds_zero_nat (2 * ‖g‖)).comp (tendsto_add_atTop_nat 1))
      have hb : ∀ x, ‖birkhoffAverage ℝ F gF (n + 1) (F x) - birkhoffAverage ℝ F g (n + 1) (F x)‖
          ≤ 2 * ‖g‖ / ((n + 1 : ℕ) : ℝ) := by
        intro x
        rw [birkhoffAverage_compContinuous hF, birkhoffAverage_apply_sub_birkhoffAverage,
          smul_eq_mul, norm_mul, norm_inv, Real.norm_natCast, div_eq_inv_mul]
        gcongr
        refine (norm_sub_le _ _).trans ?_
        linarith [g.norm_coe_le_norm (F^[n + 1] (F x)), g.norm_coe_le_norm (F x)]
      calc ‖∫ x, birkhoffAverage ℝ F gF (n + 1) (F x) ∂m -
            ∫ x, birkhoffAverage ℝ F g (n + 1) (F x) ∂m‖
          = ‖∫ x, (birkhoffAverage ℝ F gF (n + 1) (F x) -
            birkhoffAverage ℝ F g (n + 1) (F x)) ∂m‖ := by
            rw [integral_sub (hint gF _) (hint g _)]
        _ ≤ 2 * ‖g‖ / ((n + 1 : ℕ) : ℝ) * m.real univ :=
            norm_integral_le_of_norm_le_const (Eventually.of_forall hb)
        _ = 2 * ‖g‖ / ((n + 1 : ℕ) : ℝ) := by simp
    have h1 := ((hxconv gF).sub (hxconv g))
    have h2 := hdiff.comp hψ.tendsto_atTop
    have h3 := tendsto_nhds_unique h1 h2
    have h4 : ∫ y, gF y ∂(μh : Measure E3) = ∫ y, g (F y) ∂(μh : Measure E3) := rfl
    linarith
  -- the `p`-marginal: densities and Corollary 8.1
  set u₁ := u1 cd F h m with hu₁
  have hdens := density hS hF hmaps hmU hm
  have hDint := integrable_density hS hF hmaps hmU hm
  obtain ⟨Pu, hPi, hPconv, hPnn⟩ := hCes u₁ (hDint 0) (hdens 0).2.1
  set Q := hPi.aestronglyMeasurable.aemeasurable.mk Pu with hQdef
  have hQm : Measurable Q := hPi.aestronglyMeasurable.aemeasurable.measurable_mk
  have hQeq : Pu =ᵐ[cd.area] Q := hPi.aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hQnn : 0 ≤ᵐ[cd.area] Q := (hPnn.and hQeq).mono fun s hs => hs.2 ▸ hs.1
  have hQi : Integrable Q cd.area := hPi.congr hQeq
  set v : ℕ → cd.St → ℝ := fun n s =>
    ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), (cd.transfer F h)^[k] u₁ s with hvdef
  have hvi : ∀ n, Integrable (v n) cd.area := fun n =>
    (integrable_finsetSum _ fun k _ => hDint k).const_mul _
  have hvconv : Tendsto (fun n => ∫⁻ s, ‖v n s - Q s‖ₑ ∂cd.area) atTop (𝓝 0) := by
    refine (hPconv.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
    exact lintegral_congr_ae (hQeq.mono fun s hs => by simp only [hvdef, hs])
  have hpint : ∀ (f : cd.St →ᵇ ℝ) (n : ℕ),
      ∫ s, f s ∂((P n).map continuous_snd.aemeasurable : Measure cd.St) =
        ∫ s, v n s * f s ∂cd.area := by
    intro f n
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map continuous_snd.aemeasurable f.continuous.aestronglyMeasurable]
    change ∫ q, f q.2 ∂(cd.avgLaw F h m n) = _
    have hav := integral_avgLaw hS hF hmaps hmU n (f.compContinuous ⟨Prod.snd, continuous_snd⟩)
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at hav
    rw [hav]
    have hk : ∀ k, ∫ q, f q.2 ∂(cd.jointLaw F h m k) =
        ∫ s, (cd.transfer F h)^[k] u₁ s * f s ∂cd.area := fun k => by
      rw [← integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable,
        (hdens k).1, integral_withDensity_ofReal (hdens k).2.2 (hdens k).2.1]
    simp_rw [hk]
    rw [← integral_finsetSum _ fun k _ =>
      (hDint k).mul_bdd f.continuous.aestronglyMeasurable (Eventually.of_forall fun s => f.norm_coe_le_norm s),
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [hvdef, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rfl
  have hptend : ∀ f : cd.St →ᵇ ℝ, Tendsto (fun n => ∫ s, v n s * f s ∂cd.area) atTop
      (𝓝 (∫ s, Q s * f s ∂cd.area)) := by
    intro f
    refine tendsto_integral_of_L1 _ (hQi.aestronglyMeasurable.mul f.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun n => (hvi n).mul_bdd f.continuous.aestronglyMeasurable
        (Eventually.of_forall fun s => f.norm_coe_le_norm s)) ?_
    have hb : ∀ n, ∫⁻ s, ‖v n s * f s - Q s * f s‖ₑ ∂cd.area ≤
        ‖f‖ₑ * ∫⁻ s, ‖v n s - Q s‖ₑ ∂cd.area := by
      intro n
      rw [← lintegral_const_mul' _ _ enorm_ne_top]
      refine lintegral_mono fun s => ?_
      rw [← sub_mul, enorm_mul, mul_comm]
      gcongr
      exact enorm_le_iff_norm_le.2 (f.norm_coe_le_norm s)
    have := ENNReal.Tendsto.const_mul hvconv (Or.inr (enorm_ne_top (x := f)))
    rw [mul_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this
      (fun n => zero_le) hb
  have hωsnd : ((ω.map continuous_snd.aemeasurable : ProbabilityMeasure cd.St) : Measure cd.St) =
      cd.area.withDensity (fun s => ENNReal.ofReal (Q s)) := by
    haveI : IsFiniteMeasure (cd.area.withDensity fun s => ENNReal.ofReal (Q s)) :=
      isFiniteMeasure_withDensity_ofReal hQi.2
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    have h1 := ((ProbabilityMeasure.continuous_map continuous_snd).tendsto ω).comp hωlim
    have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h1 f
    have h3 := (hptend f).comp hψ.tendsto_atTop
    rw [integral_withDensity_ofReal hQm hQnn]
    exact tendsto_nhds_unique (h2.congr fun i => hpint f (ψ i)) h3
  -- Lemma 10.2: plaque-saturated Lebesgue-null sets are `μ_h`-null
  have hstarμ : ∀ A : Set E3, MeasurableSet A → cd.Saturated h U A → volume A = 0 →
      (μh : Measure E3) A = 0 := by
    intro A hAm hAsat hA0
    have hE : MeasurableSet {st : cd.St | cd.emb st ∈ A} := (continuous_emb hS).measurable hAm
    have hpA : (ω : Measure (E3 × cd.St)) (Prod.snd ⁻¹' {st | cd.emb st ∈ A}) = 0 := by
      have h1 : ((ω.map continuous_snd.aemeasurable : ProbabilityMeasure cd.St) : Measure cd.St)
          {st | cd.emb st ∈ A} = 0 := by
        rw [hωsnd]
        exact withDensity_absolutelyContinuous _ _ (hSatN A hAm hAsat hA0)
      rwa [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_snd hE] at h1
    rw [hμh_coe, Measure.map_apply measurable_fst hAm]
    refine measure_mono_null ?_ (measure_union_null hpA hωC)
    intro q hq
    by_cases hqC : q ∈ cd.carrier h U
    · left
      exact hAsat.2 q.1 hq (cd.emb q.2) (hS.disc_sub q.2 hqC.2.1) hqC.2.2
    · right; exact hqC
  -- the argument with `A_g`, for every bounded continuous `g`
  have hgen := ae_tendsto_of_zero_one cd hF hUc hUpos hmaps hS.contract hZero hB μh hinv hμU
    hstarμ m hm hψ hxconv
  -- a countable dense family: a.e. `x ∈ U` is `F`-generic for `μ_h`
  obtain ⟨D, hDcount, hDd⟩ := exists_countable_dense hUc
  haveI := hDcount.to_subtype
  have hall : ∀ᵐ x ∂(volume.restrict U), x ∈ U ∧ ∀ d : D,
      Tendsto (fun n => birkhoffAverage ℝ F (d : E3 →ᵇ ℝ) n x) atTop
        (𝓝 (∫ y, (d : E3 →ᵇ ℝ) y ∂(μh : Measure E3))) :=
    (ae_restrict_mem hUm).and (ae_all_iff.2 fun d => hgen d)
  refine ⟨μh, hall.mono fun x hx => ?_⟩
  rw [mem_basin_iff]
  intro g
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨d, hdD, hd⟩ := hDd g (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hx.2 ⟨d, hdD⟩) (ε / 4) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : |birkhoffAverage ℝ F g n x - birkhoffAverage ℝ F d n x| ≤ ε / 4 :=
    abs_birkhoffAverage_sub_le (by positivity) (fun k => (hd _ (hmaps.iterate k hx.1)).le) n
  have h2 : |∫ y, g y ∂(μh : Measure E3) - ∫ y, d y ∂(μh : Measure E3)| ≤ ε / 4 := by
    rw [← integral_sub (g.integrable _) (d.integrable _)]
    have := norm_integral_le_of_norm_le_const (μ := (μh : Measure E3))
      (f := fun y => g y - d y) (C := ε / 4)
      ((ChainData.ae_of_compl_null hμUc).mono fun y hy => by
        rw [Real.norm_eq_abs]; exact (hd y hy).le)
    simpa using this
  have h3 := hN n hn
  rw [Real.dist_eq] at h3 ⊢
  rw [abs_le] at h1 h2
  rw [abs_lt] at h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]


/-- **Lemma 10.3 for `F_h = Φ_h^{⌊T/h⌋}`**, from the hypotheses `StepCesaro`
(Corollary 8.1), `StepZeroOne` (Proposition 9.3), `StepSaturatedNull` (Lemma 4.12), `StepChain` (the setting of the chain) and `BirkhoffPointwise`: given the
conclusion of Proposition 5.1 (`W n < 1` for some `n`), there is `h₁ > 0` such that for
`0 < h < h₁`, `F_h` has a probability measure whose `F_h`-basin contains Lebesgue-a.e. point of
`U = {V ≤ c}`. -/
theorem exists_ae_basin_Fh (φ : ℝ → E3 → E3) (Λ : Set E3) (μ : ProbabilityMeasure E3) (V : E3 → ℝ)
    (c₀ c T s : ℝ) (sd : SecData) (W : ℕ → ℝ) (cd : ChainData)
    (hc : 0 < c) (hcc : c ≤ c₀)
    (hChain : StepChain φ Λ μ V c₀ sd c T cd) (hSatN : StepSaturatedNull φ Λ μ V c₀ sd c cd)
    (hCes : StepCesaro φ Λ μ V c₀ sd T s W cd) (hZero : StepZeroOne φ Λ μ V c₀ sd c T W cd)
    (hB : BirkhoffPointwise) (hInp : Inputs φ Λ μ V c₀ sd) (hW : ∃ n, W n < 1) :
    ∃ h₁ > 0, ∀ h, 0 < h → h < h₁ →
      ∃ ν : ProbabilityMeasure E3,
        ∀ᵐ x ∂(volume.restrict {x | V x ≤ c}), x ∈ basin ((rk4 h)^[⌊T / h⌋₊]) ν := by
  have hSH := hInp.1
  have hFL := hInp.2.2.2.1
  set U := {x | V x ≤ c} with hUdef
  have hVc : Continuous V := hFL.V_smooth.continuous
  have hUc : IsCompact U := hFL.V_compact.of_isClosed_subset (isClosed_le hVc continuous_const)
    (fun x hx => le_trans hx hcc)
  have hUpos : 0 < volume U := by
    have hopen : IsOpen {x | V x < c} := isOpen_lt hVc continuous_const
    have h0 : (0 : E3) ∈ {x | V x < c} := by
      show V 0 < c; rw [(hFL.V_zero 0).2 hSH.zero_mem]; exact hc
    exact lt_of_lt_of_le (hopen.measure_pos volume ⟨0, h0⟩)
      (measure_mono fun x (hx : V x < c) => (le_of_lt hx : V x ≤ c))
  obtain ⟨h₀₁, hh₀₁, htrap⟩ := rk4_sublevel hc hFL.V_smooth hUc (fun x h1 h2 =>
    hFL.V_decrease x (le_trans h2 hcc) (fun hx => by
      have := (hFL.V_zero x).2 hx; linarith [half_pos hc]))
  obtain ⟨h₀₂, hh₀₂, hset⟩ := hChain hInp
  obtain ⟨h₀₃, hh₀₃, hstar⟩ := hSatN hInp
  obtain ⟨C, h₀₄, hh₀₄, hcor⟩ := hCes hInp hW
  obtain ⟨h₀₅, hh₀₅, hzo⟩ := hZero hInp hW
  refine ⟨min (min h₀₁ h₀₂) (min h₀₃ (min h₀₄ h₀₅)), lt_min (lt_min hh₀₁ hh₀₂)
    (lt_min hh₀₃ (lt_min hh₀₄ hh₀₅)), fun h hh0 hh => ?_⟩
  have hh1 : h < h₀₁ := lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_left _ _))
  have hh2 : h < h₀₂ := lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_right _ _))
  have hh3 : h < h₀₃ := lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_left _ _))
  have hh4 : h < h₀₄ := lt_of_lt_of_le hh
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh5 : h < h₀₅ := lt_of_lt_of_le hh
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hFeq : Fh φ T h = (rk4 h)^[⌊T / h⌋₊] := Fh_of_ne hh0.ne'
  have hmaps1 : MapsTo (rk4 h) U U := fun x hx => le_of_lt (htrap h hh0 hh1 x hx)
  have hF : Continuous (Fh φ T h) := by rw [hFeq]; exact (continuous_rk4 h).iterate _
  have hmaps : MapsTo (Fh φ T h) U U := by rw [hFeq]; exact hmaps1.iterate _
  obtain ⟨ν, hν⟩ := ae_generic_of_chain cd (hset h hh0 hh2) hF hmaps hUc hUpos
    (fun u hu hu0 => by
      obtain ⟨Pu, hPi, hPc, -, -, -, hPnn⟩ := hcor h hh0.le hh4 u hu
      exact ⟨Pu, hPi, hPc, hPnn hu0⟩)
    (fun A hA hsat hinv => hzo h hh0 hh5 A hA hsat hinv)
    (fun A hA hsat h0 => hstar h hh0 hh3 A hA hsat h0) hB
  exact ⟨ν, by rw [← hFeq]; exact hν⟩

end LorenzMap
