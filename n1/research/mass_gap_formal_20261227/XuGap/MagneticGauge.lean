import XuGap.MagneticMajorana
import XuGap.GaugeMajorana

/-!
# Gauge covariance with the magnetic sheet fixed
-/

noncomputable section
open Matrix
open scoped Kronecker
namespace XuGap

variable {n : ℕ} [NeZero n]

theorem magneticShift_gauge (g : BoxSite n → GaugeSU) (U : BoxGauge n) (i : Fin 4) :
    SemiconjBy (fullGauge g) (magneticShift U i) (magneticShift (gaugeChange g U) i) := by
  unfold SemiconjBy fullGauge magneticShift
  rw [plainShift_gauge, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_assoc,
    unitary.star_mul_self_of_mem (colorGauge_unitary g), mul_one, mul_one]

theorem magnetic_kernel_gauge (g : BoxSite n → GaugeSU) (U : BoxGauge n) :
    SemiconjBy (fullGauge g) (magneticFrame U).kernel (magneticFrame (gaugeChange g U)).kernel := by
  have h₁ := SemiconjBy.one_right (fullGauge g)
  have hi (i : Fin 4) : SemiconjBy (fullGauge g)
      ((magneticFrame U).direction i) ((magneticFrame (gaugeChange g U)).direction i) := by
    have ht := magneticShift_gauge g U i
    have hd := covariant_star ht (fullGauge_unitary g)
    have hs : SemiconjBy (fullGauge g) (liftSpin n (boxGamma i)) (liftSpin n (boxGamma i)) :=
      fullGauge_liftSpin _ _
    exact (h₁.sub_right (covariant_real_smul (ht.add_right hd) _)).add_right
      (hs.mul_right (covariant_real_smul (ht.sub_right hd) _))
  have hc : SemiconjBy (fullGauge g) (spinGrade n) (spinGrade n) := fullGauge_liftSpin _ _
  simp only [SpinTransport.kernel, SpinTransport.negativeWilson, Fin.sum_univ_four]
  exact hc.mul_right
    (h₁.neg_right.add_right ((((hi 0).add_right (hi 1)).add_right (hi 2)).add_right (hi 3)))

theorem magneticOverlap_gauge (g : BoxSite n → GaugeSU) (U : BoxGauge n) :
    SemiconjBy (fullGauge g) (magneticOverlap U) (magneticOverlap (gaugeChange g U)) := by
  have hp : SemiconjBy (fullGauge g) (polarSign (magneticFrame U).kernel)
      (polarSign (magneticFrame (gaugeChange g U)).kernel) :=
    (polarSign_intertwine (fullGauge_unitary g) (magneticFrame U).kernel_star
      (magnetic_kernel_gauge g U).eq.symm).symm
  have hc : SemiconjBy (fullGauge g) (spinGrade n) (spinGrade n) := fullGauge_liftSpin _ _
  exact covariant_real_smul ((SemiconjBy.one_right _).add_right (hc.mul_right hp)) _

theorem magneticMajorana_gauge (g : BoxSite n → GaugeSU) (U : BoxGauge n) :
    (fullGauge g)ᵀ * magneticMajorana (gaugeChange g U) * fullGauge g = magneticMajorana U := by
  have hc : SemiconjBy (fullGauge g) (chargeForm n) (chargeForm n) := fullGauge_charge _
  have h := hc.mul_right (magneticOverlap_gauge g U)
  rw [fullGauge_transpose, mul_assoc, magneticMajorana, ← h.eq, ← mul_assoc,
    unitary.star_mul_self_of_mem (fullGauge_unitary g), one_mul]
  rfl

end XuGap

#print axioms XuGap.magneticShift_gauge
#print axioms XuGap.magnetic_kernel_gauge
#print axioms XuGap.magneticOverlap_gauge
#print axioms XuGap.magneticMajorana_gauge
