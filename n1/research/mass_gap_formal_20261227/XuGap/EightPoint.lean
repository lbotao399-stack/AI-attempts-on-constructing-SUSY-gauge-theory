import XuGap.SpinMinorSign
import XuGap.SourceIntegral

/-!
# No cancellation of the eight-row coefficient

The complementary polynomial has one fixed real sign relative to
its value at mass one. A single nonzero massless coefficient at
a point of positive gauge density yields a nonzero Haar integral.
-/

noncomputable section
open Matrix Equiv MeasureTheory
namespace XuGap

variable {n : ℕ} [NeZero n] {K P : Type*} [Fintype K] [Fintype P] [DecidableEq P]
  {a : (K ⊕ Paired P) ≃ FullSlot n} {β : ℝ} {U : BoxGauge n}

theorem spinMinor_integral_ne (hc : separatedRows a (chargeForm n))
    (hk : separatedRows a (spinReal n)) (hu : 0 < gaugeDensity β U)
    (hp : orderedPf (remainingBlock a (majoranaMatrix U 0)) ≠ 0) :
    (∫ V, gaugeDensity β V * spinMinorValue a V 0 ∂boxHaar n) ≠ 0 := by
  let f := fun V => spinMinorReference a * (gaugeDensity β V * spinMinorValue a V 0)
  have hf : Continuous f :=
    continuous_const.mul ((gaugeDensity_continuous β).mul
      (continuous_slice_link (spinMinorValue a) (spinMinor_continuous a) 0))
  have h₀ (V : BoxGauge n) : 0 ≤ f V := by
    by_cases h : gaugeDensity β V = 0
    · simp [f, h]
    rw [show f V = gaugeDensity β V * (spinMinorReference a * spinMinorValue a V 0)
      from mul_left_comm _ _ _]
    exact mul_nonneg (gaugeDensity_nonneg _ _) (spinMinor_fixed_sign hc hk (gaugeRegion_mem h))
  have h₁ : spinMinorReference a ≠ 0 := by
    rw [← spinMinor_one a U]
    exact spinMinorValue_ne hc hk (gaugeRegion_mem hu.ne') ⟨zero_lt_one,le_rfl⟩
  have h₂ : spinMinorValue a U 0 ≠ 0 := by
    intro h
    apply hp
    rw [← Complex.conj_eq_iff_re.mp (spinMinor_real hc hk U 0)]
    exact Complex.ofReal_eq_zero.mpr h
  have h₃ : f U ≠ 0 := mul_ne_zero h₁ (mul_ne_zero hu.ne' h₂)
  have hi : 0 < ∫ V, f V ∂boxHaar n :=
    integral_pos_of_integrable_nonneg_nonzero hf
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) h₀ h₃
  unfold f at hi
  rw [integral_const_mul] at hi
  exact right_ne_zero_of_mul hi.ne'

theorem originMinor_turned (n : ℕ) [NeZero n] :
    orderedPf (remainingBlock (originMinor n) (majoranaMatrix (turnedBox n) 0)) ≠ 0 := by
  have hi := turnedBox_saturates (originSplit n)
  rw [orderedInsertion_slots, ← originMinor_rows, sourceTop_minor] at hi
  exact right_ne_zero_of_mul hi

theorem originMinor_integral_ne (n : ℕ) [NeZero n] (β : ℝ) :
    (∫ U, gaugeDensity β U * spinMinorValue (originMinor n) U 0 ∂boxHaar n) ≠ 0 :=
  spinMinor_integral_ne (originMinor_charge _) (originMinor_spin boxJ)
    (flatLinks_density (turnedBox_flat n) β) (originMinor_turned n)

def eightRows (n : ℕ) [NeZero n] : Matrix (Paired ChiralPair) (FullSlot n) ℂ :=
  coordinateRows (originModes n)

theorem eightRows_density (β : ℝ) (U : BoxGauge n) :
    sourceDensity (originSplit n) β (fun _ => 1) (fun _ => eightRows n) U =
      permutationWeight ((originSlots n).symm.trans (originMinor n)) *
        ((gaugeDensity β U * spinMinorValue (originMinor n) U 0 : ℝ) : ℂ) := by
  rw [sourceDensity, mul_one, orderedInsertion_slots, eightRows, ← originMinor_rows,
    sourceTop_minor, Complex.ofReal_mul, spinMinorValue,
    Complex.conj_eq_iff_re.mp (spinMinor_real (originMinor_charge n) (originMinor_spin boxJ) U 0)]
  exact mul_left_comm _ _ _

theorem eightRows_mean_ne (hn : Even n) (β : ℝ) :
    sourceMean (originSplit n) β (fun _ => 1) (fun _ => eightRows n) ≠ 0 := by
  rw [sourceMean]
  simp only [eightRows_density, integral_const_mul, integral_complex_ofReal]
  apply div_ne_zero _ (majoranaPartition_complex_ne hn β)
  apply mul_ne_zero _ (Complex.ofReal_ne_zero.mpr (originMinor_integral_ne n β))
  intro he
  have hh := permutationWeight_square ((originSlots n).symm.trans (originMinor n))
  rw [he,zero_mul] at hh
  exact zero_ne_one hh

end XuGap

#print axioms XuGap.spinMinor_integral_ne
#print axioms XuGap.originMinor_turned
#print axioms XuGap.originMinor_integral_ne
#print axioms XuGap.eightRows_density
#print axioms XuGap.eightRows_mean_ne
