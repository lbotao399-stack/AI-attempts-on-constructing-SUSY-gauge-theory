import MassSlope
import StripFlow

/-! # A low singular-value counting test for the tilted law

The trace of the k-th power of 1 - D*D counts small singular values with
multiplicity, assigning unit weight to each exact zero mode. Clipping that
count at one allows an arbitrarily large number of zero modes off the
favourable event. The favourable event need only have inverse-power
probability under the positive-mass law.
-/
namespace Paper.Occupied
open YM.CF MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

def lowCount (cut : Lattice N) (U : GaugeField N) (k : ℕ) : ℝ :=
  ((1 - star (overlap cut U) * overlap cut U)^k).trace.re

/-- The same list of singular values determines both the counting test
and the entire family of massive norms. -/
theorem lowCount_spectrum (cut : Lattice N) (U : GaugeField N) (h : Regular U) :
    ∃ d : Component N → ℝ, (∀ i, 0 ≤ d i) ∧ (∀ i, d i ≤ 1) ∧
      (∀ k, lowCount cut U k = ∑ i, (1 - d i)^k) ∧
      ∀ m : ℝ, ‖gluinoIntegral cut U m 0‖ ^ 4 = ∏ i, (d i + (1-d i)*m^2) := by
  let X := star (overlap cut U) * overlap cut U
  have h0 : 0 ≤ X := star_mul_self_nonneg _
  have h1 : X ≤ 1 := overlap_gram_le cut U h
  obtain ⟨V,d,hX⟩ := spectral_exists X (IsSelfAdjoint.of_nonneg h0)
  have hd0 : 0 ≤ d := (spectral_le V 0 d).mp (by rw [spectral_zero, ← hX]; exact h0)
  have hd1 : d ≤ 1 := (spectral_le V d 1).mp (by rw [spectral_one, ← hX]; exact h1)
  refine ⟨d,hd0,hd1,?_,fun m => ?_⟩
  · intro k
    change ((1 - X)^k).trace.re = _
    rw [hX, ← spectral_one V, spectral_sub, spectral_pow, spectral, Fock.trace_twist, Matrix.trace_diagonal]
    simp only [Complex.re_sum,Complex.ofReal_re,Pi.pow_apply,Pi.sub_apply,Pi.one_apply]
  let e := fun i => d i + (1-d i)*m^2
  have he : e = m^2 • (1 : Component N → ℝ) + (1-m^2) • d := by
    funext i
    simp only [e,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul]
    ring
  have hy : star (massive cut U m) * massive cut U m = spectral V e := by
    rw [massive_gram cut U h,he,← spectral_add,← spectral_smul,← spectral_smul,spectral_one,← hX]
  have hdet : (spectral V e).det = ((∏ i, e i : ℝ) : ℂ) := by
    rw [spectral,twist_formula,Matrix.det_mul,Matrix.det_mul,mul_right_comm,
      ← Matrix.det_mul,show V.val * star V.val = 1 from V.property.2,
      Matrix.det_one,one_mul,Matrix.det_diagonal,Complex.ofReal_prod]
  rw [← massive_gram_det cut U h,hy,hdet,Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg (Finset.prod_nonneg (f := e) fun i _ =>
    add_nonneg (hd0 i) (mul_nonneg (sub_nonneg.mpr (hd1 i)) (sq_nonneg m)))

private theorem prod_complement {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) :
    max 0 (1 - ∑ i ∈ s, f i) ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hp : 0 ≤ (1 - f a) := sub_nonneg.mpr (h1 a)
    apply max_le (mul_nonneg hp (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (h1 i)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans ih) hp)
    linarith only [mul_nonneg (h0 a) (Finset.sum_nonneg (s:=s) (fun i _ => h0 i))]

private theorem lowCount_scalar {ι : Type*} [Fintype ι] (d : ι → ℝ) (k : ℕ) (m : ℝ)
    (h0 : ∀ i, 0 ≤ d i) (h1 : ∀ i, d i ≤ 1)
    (hv : (Fintype.card ι : ℝ) * ((k:ℝ)*m^2) ≤ 1/2) :
    max 0 (1 - ∑ i, (1 - d i)^k) * (∏ i, (d i + (1-d i)*m^2)) ≤
      2 * ∏ i, d i := by
  let f := fun i => (1-d i)^k
  let y := fun i => d i + (1-d i)*m^2
  have hf0 (i) : 0 ≤ f i := pow_nonneg (sub_nonneg.mpr (h1 i)) _
  have hf1 (i) : f i ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr (h1 i)) (sub_le_self _ (h0 i))
  have hy (i) : 0 ≤ y i :=
    add_nonneg (h0 i) (mul_nonneg (sub_nonneg.mpr (h1 i)) (sq_nonneg m))
  have hi (i) : (1-f i)*y i ≤ (1+(k:ℝ)*m^2)*d i := by
    have hb : 1 - f i ≤ (k:ℝ) * d i := by
      unfold f
      rw [sub_eq_add_neg 1 (d i)]
      linarith only [one_add_mul_le_pow (show -2 ≤ -d i by linarith only [h1 i]) k]
    have he : y i ≤ d i + m^2 := by
      unfold y
      linarith only [mul_nonneg (h0 i) (sq_nonneg m)]
    refine (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (hf1 i))).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg m),mul_nonneg (hf0 i) (h0 i)]
  have hpow : (∏ _i : ι, (1+(k:ℝ)*m^2)) ≤ 2 := by
    refine (Real.prod_one_add_le_exp_sum _ (f:=fun _ : ι => (k:ℝ)*m^2)
      (fun _ => by positivity)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    refine (Real.exp_le_exp.mpr hv).trans ?_
    have he := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg, ← one_div,le_div_iff₀ (Real.exp_pos _)] at he
    linarith only [he]
  refine (mul_le_mul_of_nonneg_right (prod_complement Finset.univ f hf0 hf1)
    (Finset.prod_nonneg fun i _ => hy i)).trans ?_
  rw [← Finset.prod_mul_distrib]
  refine (Finset.prod_le_prod (fun i _ => mul_nonneg (sub_nonneg.mpr (hf1 i)) (hy i))
    (fun i _ => hi i)).trans ?_
  rw [Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right hpow (Finset.prod_nonneg fun i _ => h0 i)

theorem lowCount_weight (cut : Lattice N) (U : GaugeField N) (h : Regular U)
    {k : ℕ} {m : ℝ} (hv : 24 * (N.val:ℝ)^4 * k * m^2 ≤ 1) :
    max 0 (1 - lowCount cut U k) * ‖gluinoIntegral cut U m 0‖ ≤
      2 * ‖gluinoIntegral cut U 0 0‖ := by
  obtain ⟨d,h0,h1,he,hd⟩ := lowCount_spectrum cut U h
  have hc : (Fintype.card (Component N) : ℝ) = 12 * (N.val:ℝ)^4 := by
    simp only [Component,Lattice,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    push_cast
    ring
  have hp := lowCount_scalar d k m h0 h1 (by rw [hc]; linarith only [hv])
  have hf : 0 ≤ ∑ i, (1 - d i)^k :=
    Finset.sum_nonneg fun i _ => pow_nonneg (sub_nonneg.mpr (h1 i)) _
  have hmax : max 0 (1 - ∑ i, (1 - d i)^k) ≤ 1 :=
    max_le zero_le_one (sub_le_self _ hf)
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  rw [he,mul_pow,mul_pow,hd,hd]
  simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_of_le_one (le_max_left _ _) hmax (by decide : (4:ℕ) ≠ 0))
    (Finset.prod_nonneg fun i _ => add_nonneg (h0 i)
      (mul_nonneg (sub_nonneg.mpr (h1 i)) (sq_nonneg m)))).trans ?_
  exact hp.trans (mul_le_mul_of_nonneg_right (by norm_num)
    (Finset.prod_nonneg fun i _ => h0 i))


theorem lowCount_continuous (cut : Lattice N) (k : ℕ) :
    ContinuousOn (fun U => lowCount cut U k) {U | Regular U} := by
  have hd := overlap_continuous cut
  have ht : Continuous (fun X : FieldOp N => X.trace) := continuous_id.matrix_trace
  exact Complex.continuous_re.comp_continuousOn
    (ht.comp_continuousOn ((continuousOn_const.sub (hd.star.mul hd)).pow k))

section Law
variable (cut : Lattice N) {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
include h

theorem lowCount_integrable (k : ℕ) (m : ℝ) :
    Integrable (fun U => max 0 (1 - lowCount cut (fermionLinks U) k) *
      ‖gluinoIntegral cut (fermionLinks U) m 0‖) μ := by
  have hc : ContinuousOn (fun U => max 0 (1 - lowCount cut U k) *
      ‖gluinoIntegral cut U m 0‖) {U | Regular U} :=
    (continuousOn_const.sup (continuousOn_const.sub (lowCount_continuous cut k))).mul
      (integral_continuous cut m 0).norm
  have hi := (hc.comp links_continuous.continuousOn (Set.mapsTo_preimage _ _)).integrableOn_compact
    (μ:=μ) (regular_closed.preimage links_continuous).isCompact
  have hμ : μ.restrict (fermionLinks ⁻¹' {U | Regular U}) = μ :=
    Measure.restrict_eq_self_of_ae_mem h
  rw [IntegrableOn,hμ] at hi
  exact hi

theorem lowCount_integral_bound {k : ℕ} {m : ℝ}
    (hv : 24 * (N.val:ℝ)^4 * k * m^2 ≤ 1) :
    (∫ U, max 0 (1 - lowCount cut (fermionLinks U) k) *
      ‖gluinoIntegral cut (fermionLinks U) m 0‖ ∂μ) ≤ 2 * massPartition cut μ 0 := by
  rw [massPartition,← integral_const_mul]
  refine integral_mono_ae (lowCount_integrable cut h k m)
    ((gluino_mass_integrable cut h 0).norm.const_mul 2) ?_
  filter_upwards [h] with U hU
  exact lowCount_weight cut _ hU hv

/-- An inverse-power lower bound on the mean positive part suffices.
The comparison law may assign positive probability to rank-deficient fields. -/
theorem mass_slope_lowCount {k : ℕ} {m t α : ℝ} (hm : 0 < m) (ht : 0 < t)
    (ha : 0 < α) (ha1 : α ≤ 1) (htm : 4*t ≤ α*m)
    (hv : 24 * (N.val:ℝ)^4 * k * m^2 ≤ 1)
    (hc : α * massPartition cut μ m ≤ ∫ U, max 0 (1 - lowCount cut (fermionLinks U) k) *
      ‖gluinoIntegral cut (fermionLinks U) m 0‖ ∂μ) :
    2*t*_root_.deriv (massPartition cut μ) t ≤ massPartition cut μ t := by
  have hb := hc.trans (lowCount_integral_bound cut h hv)
  rw [(massPartition_hasDerivAt cut h ht).deriv,← massVacuum_eval cut h ht.le]
  refine mass_slope_of_bound _ (massVacuum_nonneg cut h) hm ht.le (B:=2/α) ?_ ?_ ?_
  · linarith only [ht,htm,mul_le_mul_of_nonneg_right ha1 hm.le]
  · field_simp
    linarith only [htm]
  rw [massVacuum_eval cut h hm.le,massVacuum_eval cut h le_rfl]
  field_simp
  linarith only [hb]

/-- A convenient event version. No hypothesis on the complement of E. -/
theorem lowCount_on_event {E : Set (GaugeField (N*2))} {k : ℕ} {m α : ℝ}
    (he : ∀ᵐ U ∂μ.restrict E, lowCount cut (fermionLinks U) k ≤ 1/2)
    (hp : α * massPartition cut μ m ≤ ∫ U in E, ‖gluinoIntegral cut (fermionLinks U) m 0‖ ∂μ) :
    α/2 * massPartition cut μ m ≤ ∫ U, max 0 (1 - lowCount cut (fermionLinks U) k) *
      ‖gluinoIntegral cut (fermionLinks U) m 0‖ ∂μ := by
  have hi := lowCount_integrable cut h k m
  rw [show α/2 = 1/2 * α by ring,mul_assoc]
  refine (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  rw [← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s:=E) hi
    (ae_of_all μ fun _ => mul_nonneg (le_max_left _ _) (norm_nonneg _)))
  refine integral_mono_ae ((gluino_mass_integrable cut h m).norm.integrableOn.const_mul _)
    hi.integrableOn ?_
  filter_upwards [he] with U hu
  exact mul_le_mul_of_nonneg_right (le_trans (by linarith only [hu]) (le_max_right _ _))
    (norm_nonneg _)


theorem mass_slope_count_power (d q : ℕ) (hn : 8 ≤ N.val) :
    let m := ((N.val:ℝ)^(d+3))⁻¹
    let t := ((N.val:ℝ)^(d+q+4))⁻¹
    ((N.val:ℝ)^q)⁻¹ / 2 * massPartition cut μ m ≤
      (∫ U, max 0 (1 - lowCount cut (fermionLinks U) (N.val^(2*d))) *
        ‖gluinoIntegral cut (fermionLinks U) m 0‖ ∂μ) →
    2*t*_root_.deriv (massPartition cut μ) t ≤ massPartition cut μ t := by
  intro m t hc
  have hN : (8:ℝ) ≤ N.val := by exact_mod_cast hn
  have hp : (0:ℝ) < N.val := by linarith
  refine mass_slope_lowCount cut h (inverse_power_mass N (d+3)).1
    (inverse_power_mass N (d+q+4)).1 (by positivity)
    (by linarith only [(inverse_power_mass N q).2.1]) ?_ ?_ hc
  · unfold t
    rw [pow_add _ (d+q),pow_add _ d q,pow_add _ d 3]
    field_simp
    linarith only [hN]
  · rw [Nat.cast_pow,mul_comm 2 d,pow_mul,pow_add _ d 3]
    field_simp
    nlinarith only [hN]

end Law

/-- A sufficient test on any selected event, expressed in the original
Gram operator. The threshold may shrink with volume. -/
theorem lowCount_of_gram (cut : Lattice N) (U : GaugeField N) (h : Regular U)
    {k : ℕ} {a : ℝ} (hs : Real.log (24*(N.val:ℝ)^4) ≤ k*a)
    (hg : a • (1:FieldOp N) ≤ star (overlap cut U) * overlap cut U) :
    lowCount cut U k ≤ 1/2 := by
  let X := star (overlap cut U) * overlap cut U
  have h0 : 0 ≤ X := star_mul_self_nonneg _
  have h1 : X ≤ 1 := overlap_gram_le cut U h
  obtain ⟨V,d,hX⟩ := spectral_exists X (IsSelfAdjoint.of_nonneg h0)
  have hd1 : d ≤ 1 := (spectral_le V d 1).mp (by rw [spectral_one, ← hX]; exact h1)
  have hd : a • (1:Component N → ℝ) ≤ d :=
    (spectral_le V _ d).mp (by rw [← spectral_smul,spectral_one, ← hX]; exact hg)
  have ha (i) : a ≤ d i := by simpa using hd i
  have hn : (0:ℝ) < N.val := by exact_mod_cast N.pos
  have hi (i) : (1-d i)^k ≤ (24*(N.val:ℝ)^4)⁻¹ := by
    refine (pow_le_pow_left₀ (sub_nonneg.mpr (hd1 i))
      (show 1-d i ≤ Real.exp (-a) by linarith only [ha i,Real.add_one_le_exp (-a)]) k).trans ?_
    rw [← Real.exp_nat_mul,mul_neg,Real.exp_neg]
    exact inv_anti₀ (by positivity) ((Real.log_le_iff_le_exp (by positivity)).mp hs)
  have hc : (Fintype.card (Component N) : ℝ) = 12 * (N.val:ℝ)^4 := by
    simp only [Component,Lattice,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    push_cast
    ring
  change ((1 - X)^k).trace.re ≤ _
  rw [hX, ← spectral_one V, spectral_sub, spectral_pow, spectral, Fock.trace_twist, Matrix.trace_diagonal]
  simp only [Complex.re_sum,Complex.ofReal_re,Pi.pow_apply,Pi.sub_apply,Pi.one_apply]
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc]
  field_simp
  norm_num

end
end Paper.Occupied

namespace Paper.Reflection
open Occupied MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
variable {N : ℕ+}

/-- Only inverse-power probability of the favourable event is required under
the tilted massive law. All other fields, including topological sectors
with exact zero modes, remain in the massive normalization. -/
theorem strip_slope_of_event (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (d q : ℕ) (hn : 8 ≤ N.val) (E : Set (GaugeField (N*2))) :
    let μ := stripPath (weightLaw (wilsonFamily N β hw)) 1
    let Z := massPartition (opposite N) μ
    let m := ((N.val:ℝ)^(d+3))⁻¹
    let t := ((N.val:ℝ)^(d+q+4))⁻¹
    (∀ᵐ U ∂μ.restrict E,
      lowCount (opposite N) (fermionLinks U) (N.val^(2*d)) ≤ 1/2) →
    ((N.val:ℝ)^q)⁻¹ * Z m ≤
      (∫ U in E, ‖gluinoIntegral (opposite N) (fermionLinks U) m 0‖ ∂μ) →
    2*t*_root_.deriv Z t ≤ Z t := by
  intro μ Z m t he hp
  have hr := (stripPath_ae _ 1 _).mpr (weightLaw_regular (wilsonFamily N β hw))
  exact mass_slope_count_power (opposite N) hr d q hn
    (lowCount_on_event (opposite N) hr he hp)

end
end Paper.Reflection
