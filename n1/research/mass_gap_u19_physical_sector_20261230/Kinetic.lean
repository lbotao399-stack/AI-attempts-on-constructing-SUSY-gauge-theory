import XuGap.ActualU2FlatInvertibility

/-! Commuting shifts with a trivial *joint* kernel of symmetric differences.
This generalizes the Gram calculation of ActualU2FlatKinetic. No single
difference needs to be invertible. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexOrder
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1WilsonGapAlgebraU01 (WilsonFrame Switch)
namespace PhysicalSector

variable {n : ℕ} [NeZero n] (W : WilsonFrame (Slot n))

def kinetic := ∑ μ, W.gamma μ * W.diff μ
def wilsonEven := -1 + ∑ μ, W.lap μ

theorem kinetic_star : star (kinetic W) = -kinetic W := by
  rw [kinetic, star_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_mul, W.gammaSA, W.diff_skew, neg_mul, ← (W.spin_diff i i).eq]

theorem wilsonEven_star : star (wilsonEven W) = wilsonEven W := by
  simp only [wilsonEven, star_add, star_neg, star_one, star_sum, W.lap_star]

omit [NeZero n] in
theorem parts : W.H0 = wilsonEven W + kinetic W := by
  rw [WilsonFrame.H0, wilsonEven, kinetic]
  simp only [WilsonFrame.inc, Finset.sum_add_distrib, add_assoc]

variable (h : ∀ μ ν, Commute (W.T μ) (W.T ν))
include h

theorem difference_commute (μ ν : Fin 4) : Commute (W.diff μ) (W.diff ν) := by
  have t : Switch (W.T μ) (W.T ν) 0 := Switch.fromCommute (h μ ν)
  have e := W.diff_switch (W.diff_switch t).symm
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm e (norm_nonneg _)))).symm

theorem scalar_commute (μ ν : Fin 4) : Commute (W.lap μ) (W.diff ν) := by
  have t : Switch (W.T ν) (W.T μ) 0 := Switch.fromCommute (h ν μ)
  have e := W.lap_switch (W.diff_switch t).symm
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm e (norm_nonneg _)))

theorem wilson_commute : Commute (wilsonEven W) (kinetic W) := by
  unfold wilsonEven kinetic Commute SemiconjBy
  simp only [add_mul, mul_add, neg_mul, mul_neg, one_mul, mul_one, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    ((W.spin_lap i j).symm.mul_right (scalar_commute W h j i)).eq

theorem wilson_normal : Commute W.H0 (star W.H0) := by
  rw [parts, star_add, wilsonEven_star, kinetic_star]
  unfold Commute SemiconjBy
  simp only [add_mul, mul_add, mul_neg, neg_mul, neg_neg]
  rw [(wilson_commute W h).eq]
  abel

theorem joint_gram : star (kinetic W) * kinetic W = ∑ μ, star (W.diff μ) * W.diff μ := by
  let B (i : Fin 4) := W.gamma i * W.diff i
  have prod (i j : Fin 4) : B i * B j = (W.gamma i * W.gamma j) * (W.diff i * W.diff j) := by
    unfold B
    rw [mul_assoc, ← mul_assoc (W.diff i), ← (W.spin_diff j i).eq, mul_assoc, ← mul_assoc]
  have anti (i j : Fin 4) (d : i ≠ j) : B i * B j + B j * B i = 0 := by
    rw [prod, prod, W.cliff i j d, (difference_commute W h i j).eq, neg_mul, neg_add_cancel]
  have sq (i : Fin 4) : B i * B i = W.diff i * W.diff i := by rw [prod, W.gammaSq, one_mul]
  have e : kinetic W * kinetic W =
      (B 0*B 0+B 1*B 1+B 2*B 2+B 3*B 3)+
      (B 0*B 1+B 1*B 0)+(B 0*B 2+B 2*B 0)+(B 0*B 3+B 3*B 0)+
      (B 1*B 2+B 2*B 1)+(B 1*B 3+B 3*B 1)+(B 2*B 3+B 3*B 2) := by
    change (∑ i, B i) * (∑ i, B i) = _
    simp only [Fin.sum_univ_four]
    noncomm_ring
  rw [kinetic_star, neg_mul, e, anti 0 1 (by decide), anti 0 2 (by decide), anti 0 3 (by decide),
    anti 1 2 (by decide), anti 1 3 (by decide), anti 2 3 (by decide)]
  simp only [sq, add_zero, Fin.sum_univ_four, W.diff_skew, neg_mul, neg_add]

theorem joint_zero (w : Slot n → ℂ) (hw : kinetic W *ᵥ w = 0) (μ : Fin 4) :
    W.diff μ *ᵥ w = 0 := by
  have z : (∑ i, star (W.diff i *ᵥ w) ⬝ᵥ (W.diff i *ᵥ w)) = 0 := by
    have a : star w ⬝ᵥ ((star (kinetic W) * kinetic W) *ᵥ w) = 0 := by
      rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero, dotProduct_zero]
    rw [joint_gram W h] at a
    have e (B : Op n) : star w ⬝ᵥ ((star B * B) *ᵥ w) = star (B *ᵥ w) ⬝ᵥ (B *ᵥ w) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
        Matrix.star_eq_conjTranspose]
    simpa only [Fin.sum_univ_four, Matrix.add_mulVec, dotProduct_add, e] using a
  exact dotProduct_star_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => dotProduct_star_self_nonneg _)).mp z μ
      (Finset.mem_univ μ))

omit h [NeZero n] in
theorem fixed_even (w : Slot n → ℂ) (μ : Fin 4) (hw : W.diff μ *ᵥ w = 0) (he : Even n) :
    W.T μ ^ n *ᵥ w = w := by
  have d : W.T μ *ᵥ w = star (W.T μ) *ᵥ w := by
    rw [WilsonFrame.diff, Matrix.smul_mulVec_assoc, Matrix.sub_mulVec, smul_eq_zero] at hw
    exact sub_eq_zero.mp (hw.resolve_left (by norm_num))
  have t : (W.T μ ^ 2) *ᵥ w = w := by
    rw [pow_two, ← Matrix.mulVec_mulVec, d, Matrix.mulVec_mulVec, W.shiftR, Matrix.one_mulVec]
  obtain ⟨k, hk⟩ := he
  rw [show (W.T μ) ^ n = ((W.T μ)^2)^k by rw [← pow_mul, two_mul, ← hk]]
  clear hk
  induction k with
  | zero => rw [pow_zero, Matrix.one_mulVec]
  | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, t, ih]

theorem kinetic_unit (he : Even n)
    (p : ∀ w : Slot n → ℂ, (∀ μ, W.T μ ^ n *ᵥ w = w) → w = 0) :
    IsUnit (kinetic W) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v e
  have z : kinetic W *ᵥ (u-v) = 0 := by rw [Matrix.mulVec_sub, e, sub_self]
  exact sub_eq_zero.mp (p _ fun μ => fixed_even W _ μ (joint_zero W h _ z μ) he)

#print axioms PhysicalSector.kinetic
#print axioms PhysicalSector.wilsonEven
#print axioms PhysicalSector.kinetic_star
#print axioms PhysicalSector.wilsonEven_star
#print axioms PhysicalSector.parts
#print axioms PhysicalSector.difference_commute
#print axioms PhysicalSector.scalar_commute
#print axioms PhysicalSector.wilson_commute
#print axioms PhysicalSector.wilson_normal
#print axioms PhysicalSector.joint_gram
#print axioms PhysicalSector.joint_zero
#print axioms PhysicalSector.fixed_even
#print axioms PhysicalSector.kinetic_unit
end PhysicalSector
