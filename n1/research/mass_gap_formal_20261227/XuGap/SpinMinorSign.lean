import XuGap.ComplementLower
import XuGap.OriginBlock

/-!
# A fixed sign for every spin-complete coordinate insertion

On the positive interpolation interval the compressed charge form
is regular. At zero it may be singular. The sign is fixed relative
to the value at one without choosing any orientation at a zero.
-/

noncomputable section
open Matrix Equiv
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap

variable {n : ℕ} [NeZero n] {K P : Type*} [Fintype K] [Fintype P] [DecidableEq P]
  {a : (K ⊕ Paired P) ≃ FullSlot n} {β m : ℝ} {U : BoxGauge n}

theorem spinReal_charge_congr (n : ℕ) [NeZero n] :
    (spinReal n)ᵀ * chargeForm n * spinReal n = chargeForm n := by
  rw [spinReal_transpose, neg_mul, chargeForm_commute, neg_mul, mul_assoc,
    spinReal_square, mul_neg, mul_one, neg_neg]

theorem spinMinor_unit (hc : separatedRows a (chargeForm n)) :
    orderedPf (remainingBlock a (chargeForm n)) ≠ 0 := by
  apply (orderedPf_ne_zero _ (remainingBlock_skew a chargeForm_transpose)).mpr
  have h := remainingBlock_regular hc chargeForm_unitary
    (show ‖(1 : CBlock (FullSlot n)) - 1‖ < 1 by simp)
  rwa [mul_one] at h

theorem spinMinor_real (hc : separatedRows a (chargeForm n))
    (hk : separatedRows a (spinReal n)) (U : BoxGauge n) (m : ℝ) :
    conj (orderedPf (remainingBlock a (majoranaMatrix U m))) =
      orderedPf (remainingBlock a (majoranaMatrix U m)) :=
  remainingBlock_real hk (spinReal_charge_congr n) (spinMinor_unit hc)
    (majoranaMatrix_conjugate _ _)

theorem spinMinor_ne (hc : separatedRows a (chargeForm n))
    (hu : U ∈ gaugeRegion n β) (hm : m ∈ Set.Ioc (0 : ℝ) 1) :
    orderedPf (remainingBlock a (majoranaMatrix U m)) ≠ 0 :=
  (orderedPf_ne_zero _ (remainingBlock_skew _ (majoranaMatrix_skew _ _))).mpr
    (remainingBlock_regular hc chargeForm_unitary
      ((massiveOverlap_bound hu hm.2).trans_lt (sub_lt_self _ hm.1)))

def spinMinorValue (a : (K ⊕ Paired P) ≃ FullSlot n) (U : BoxGauge n) (m : ℝ) : ℝ :=
  (orderedPf (remainingBlock a (majoranaMatrix U m))).re

def spinMinorReference (a : (K ⊕ Paired P) ≃ FullSlot n) : ℝ :=
  (orderedPf (remainingBlock a (chargeForm n))).re

omit [Fintype K] in
theorem spinMinor_continuous (a : (K ⊕ Paired P) ≃ FullSlot n) :
    Continuous (fun p : BoxGauge n × ℝ => spinMinorValue a p.1 p.2) :=
  Complex.continuous_re.comp (orderedPf_continuous.comp
    (majoranaMatrix_continuous.matrix_submatrix _ _))

omit [Fintype K] in
theorem spinMinor_one (a : (K ⊕ Paired P) ≃ FullSlot n) (U : BoxGauge n) :
    spinMinorValue a U 1 = spinMinorReference a := by
  rw [spinMinorValue, majoranaMatrix, massiveOverlap_one, mul_one, spinMinorReference]

theorem spinMinorValue_ne (hc : separatedRows a (chargeForm n))
    (hk : separatedRows a (spinReal n))
    (hu : U ∈ gaugeRegion n β) (hm : m ∈ Set.Ioc (0 : ℝ) 1) :
    spinMinorValue a U m ≠ 0 := by
  have he := Complex.conj_eq_iff_re.mp (spinMinor_real hc hk U m)
  intro h
  apply spinMinor_ne hc hu hm
  rw [← he]
  exact Complex.ofReal_eq_zero.mpr h

theorem spinMinor_fixed_sign (hc : separatedRows a (chargeForm n))
    (hk : separatedRows a (spinReal n)) (hu : U ∈ gaugeRegion n β) :
    0 ≤ spinMinorReference a * spinMinorValue a U 0 := by
  let f := fun t => spinMinorReference a * spinMinorValue a U t
  have hf : Continuous f := continuous_const.mul
    (continuous_slice_mass (spinMinorValue a) (spinMinor_continuous a) U)
  have hr : spinMinorReference a ≠ 0 := by
    rw [← spinMinor_one a U]
    exact spinMinorValue_ne hc hk hu ⟨zero_lt_one,le_rfl⟩
  by_contra! hneg
  have hm : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := by
    refine ⟨hneg.le, ?_⟩
    unfold f
    rw [spinMinor_one]
    exact mul_self_nonneg _
  obtain ⟨x,hx,hxe⟩ := intermediate_value_Icc zero_le_one hf.continuousOn hm
  have hx0 : 0 < x := hx.1.lt_of_ne (by
    intro he
    subst x
    exact hneg.ne hxe)
  exact (mul_ne_zero hr (spinMinorValue_ne hc hk hu ⟨hx0,hx.2⟩)) hxe

end XuGap

#print axioms XuGap.spinReal_charge_congr
#print axioms XuGap.spinMinor_unit
#print axioms XuGap.spinMinor_real
#print axioms XuGap.spinMinor_ne
#print axioms XuGap.spinMinor_continuous
#print axioms XuGap.spinMinor_one
#print axioms XuGap.spinMinorValue_ne
#print axioms XuGap.spinMinor_fixed_sign
