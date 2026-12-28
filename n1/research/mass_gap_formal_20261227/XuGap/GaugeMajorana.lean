import XuGap.FullMajorana

/-!
# Gauge changes in the full spin and colour space

Local adjoint rotations act by one real orthogonal matrix on all
fermion coordinates. Its determinant is one. The continuous sign
extension intertwines the action on the entire compact link space.
-/

noncomputable section
open Matrix
open scoped Kronecker ComplexConjugate
namespace XuGap

variable {n : ℕ} [NeZero n]

def fullGauge (g : BoxSite n → GaugeSU) : CBlock (FullSlot n) :=
  (1 : CBlock ChiralPair) ⊗ₖ colorGauge g

theorem fullGauge_unitary (g : BoxSite n → GaugeSU) : fullGauge g ∈ unitary _ := by
  have h := colorGauge_unitary g
  simp only [unitary.mem_iff, fullGauge, tensorStar, star_one, ← mul_kronecker_mul, one_mul,
    unitary.star_mul_self_of_mem h, unitary.mul_star_self_of_mem h, one_kronecker_one,
    and_self]

omit [NeZero n] in
theorem colorGauge_real (g : BoxSite n → GaugeSU) :
    barBlock (colorGauge g) = colorGauge g := by
  ext a b
  simp only [colorGauge, barBlock, map_apply, edgeMatrix, of_apply]
  split
  · apply adjColor_real
  · simp

omit [NeZero n] in
theorem fullGauge_real (g : BoxSite n → GaugeSU) : barBlock (fullGauge g) = fullGauge g := by
  rw [fullGauge, tensorBar, barBlock_one, colorGauge_real]

omit [NeZero n] in
theorem fullGauge_transpose (g : BoxSite n → GaugeSU) : (fullGauge g)ᵀ = star (fullGauge g) := by
  rw [← barBlock_star_transpose, barBlock_star, fullGauge_real]

theorem fullGauge_det (g : BoxSite n → GaugeSU) : (fullGauge g).det = 1 := by
  have he : (colorGauge g).det * (colorGauge g).det = 1 := by
    conv_lhs => lhs; rw [← det_transpose, ← barBlock_star_transpose, barBlock_star, colorGauge_real]
    rw [← det_mul, unitary.star_mul_self_of_mem (colorGauge_unitary g), det_one]
  simp only [fullGauge, det_kronecker, det_one, one_pow, one_mul, ChiralPair, Fintype.card_prod,
    Fintype.card_fin, pow_mul, pow_two, he, one_mul]

theorem fullGauge_liftSpin (g : BoxSite n → GaugeSU) (A : CBlock ChiralPair) :
    Commute (fullGauge g) (liftSpin n A) := by
  unfold Commute SemiconjBy fullGauge liftSpin
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, one_mul, mul_one, mul_one]

theorem fullGauge_charge (g : BoxSite n → GaugeSU) :
    Commute (fullGauge g) (chargeForm n) :=
  ((fullGauge_liftSpin g boxJ).mul_right (fullGauge_liftSpin g boxChir)).neg_right

theorem fullShift_gauge (g : BoxSite n → GaugeSU) (U : BoxGauge n) (i : Fin 4) :
    SemiconjBy (fullGauge g) (fullShift U i) (fullShift (gaugeChange g U) i) := by
  unfold SemiconjBy fullGauge fullShift
  rw [adjShift_gauge, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_assoc,
    unitary.star_mul_self_of_mem (colorGauge_unitary g), mul_one, mul_one]

section

variable {I : Type*} [Fintype I] [DecidableEq I] {Q A B : CBlock I}

theorem covariant_real_smul (h : SemiconjBy Q A B) (t : ℝ) :
    SemiconjBy Q (t • A) (t • B) := by
  rw [SemiconjBy, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, h.eq]

theorem covariant_star (h : SemiconjBy Q A B) (hq : Q ∈ unitary _) :
    SemiconjBy Q (star A) (star B) := by
  have hs := congrArg star h.eq
  rw [StarMul.star_mul, StarMul.star_mul] at hs
  unfold SemiconjBy
  calc
    _ = Q * (star A * star Q) * Q := by
      rw [mul_assoc Q, mul_assoc, unitary.star_mul_self_of_mem hq, mul_one]
    _ = _ := by rw [hs, ← mul_assoc, unitary.mul_star_self_of_mem hq, one_mul]

end

theorem kernel_gauge (g : BoxSite n → GaugeSU) (U : BoxGauge n) :
    SemiconjBy (fullGauge g) (physicalFrame U).kernel (physicalFrame (gaugeChange g U)).kernel := by
  have h₁ := SemiconjBy.one_right (fullGauge g)
  have hi (i : Fin 4) : SemiconjBy (fullGauge g)
      ((physicalFrame U).direction i) ((physicalFrame (gaugeChange g U)).direction i) := by
    have ht := fullShift_gauge g U i
    have hd := covariant_star ht (fullGauge_unitary g)
    have hs : SemiconjBy (fullGauge g) (liftSpin n (boxGamma i)) (liftSpin n (boxGamma i)) :=
      fullGauge_liftSpin _ _
    exact (h₁.sub_right (covariant_real_smul (ht.add_right hd) _)).add_right
      (hs.mul_right (covariant_real_smul (ht.sub_right hd) _))
  have hc : SemiconjBy (fullGauge g) (spinGrade n) (spinGrade n) := fullGauge_liftSpin _ _
  simp only [SpinTransport.kernel, SpinTransport.negativeWilson, Fin.sum_univ_four]
  exact hc.mul_right
    (h₁.neg_right.add_right ((((hi 0).add_right (hi 1)).add_right (hi 2)).add_right (hi 3)))

theorem physicalOverlap_gauge (g : BoxSite n → GaugeSU) (U : BoxGauge n) :
    SemiconjBy (fullGauge g) (physicalOverlap U) (physicalOverlap (gaugeChange g U)) := by
  have hp : SemiconjBy (fullGauge g) (polarSign (physicalFrame U).kernel)
      (polarSign (physicalFrame (gaugeChange g U)).kernel) :=
    (polarSign_intertwine (fullGauge_unitary g) (physicalFrame U).kernel_star
      (kernel_gauge g U).eq.symm).symm
  have hc : SemiconjBy (fullGauge g) (spinGrade n) (spinGrade n) := fullGauge_liftSpin _ _
  exact covariant_real_smul ((SemiconjBy.one_right _).add_right (hc.mul_right hp)) _

theorem massiveOverlap_gauge (g : BoxSite n → GaugeSU) (U : BoxGauge n) (m : ℝ) :
    SemiconjBy (fullGauge g) (massiveOverlap U m) (massiveOverlap (gaugeChange g U) m) :=
  (covariant_real_smul (SemiconjBy.one_right _) _).add_right
    (covariant_real_smul (physicalOverlap_gauge g U) _)

theorem majoranaMatrix_gauge (g : BoxSite n → GaugeSU) (U : BoxGauge n) (m : ℝ) :
    (fullGauge g)ᵀ * majoranaMatrix (gaugeChange g U) m * fullGauge g = majoranaMatrix U m := by
  have hc : SemiconjBy (fullGauge g) (chargeForm n) (chargeForm n) := fullGauge_charge _
  have h := hc.mul_right (massiveOverlap_gauge g U m)
  rw [fullGauge_transpose, mul_assoc, majoranaMatrix, ← h.eq, ← mul_assoc,
    unitary.star_mul_self_of_mem (fullGauge_unitary g), one_mul]
  rfl

end XuGap

#print axioms XuGap.fullGauge_unitary
#print axioms XuGap.colorGauge_real
#print axioms XuGap.fullGauge_real
#print axioms XuGap.fullGauge_transpose
#print axioms XuGap.fullGauge_det
#print axioms XuGap.fullGauge_liftSpin
#print axioms XuGap.fullGauge_charge
#print axioms XuGap.fullShift_gauge
#print axioms XuGap.covariant_real_smul
#print axioms XuGap.covariant_star
#print axioms XuGap.kernel_gauge
#print axioms XuGap.physicalOverlap_gauge
#print axioms XuGap.massiveOverlap_gauge
#print axioms XuGap.majoranaMatrix_gauge
