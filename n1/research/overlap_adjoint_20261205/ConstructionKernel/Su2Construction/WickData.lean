import Su2Construction.TestData
import XuGap.EquationUnits

/-! The chart uses precisely the inverse-charge contact in sources20 §4.
The parameter z selects the forward (1) and inverse (-1) maps. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {n : ℕ}

def contactForm (n : ℕ) : LinearMap.BilinForm ℂ (Test (Slot n)) :=
  pairing.comp (Matrix.vecMulLinear (-charge⁻¹))

theorem contact_read (u v : Test (Slot n)) :
    contactForm n u v = (u ᵥ* (-charge⁻¹)) ⬝ᵥ v := rfl

theorem inverse_charge : (-charge⁻¹ : Op n) = charge := by
  rw [Matrix.inv_eq_left_inv charge_inverse,neg_neg]

theorem contact_transpose : (charge (n:=n))ᵀ = -charge := by
  ext i j
  simp only [charge,liftSpin,Matrix.transpose_apply,Matrix.neg_apply]
  by_cases h : i.1 = j.1 ∧ i.2.2 = j.2.2
  · rw [if_pos h,if_pos ⟨h.1.symm,h.2.symm⟩,skew_charge]
  · rw [if_neg h,if_neg (fun he => h ⟨he.1.symm,he.2.symm⟩),neg_zero]

theorem contact_flip (u v : Test (Slot n)) : contactForm n v u = -contactForm n u v := by
  rw [contact_read,contact_read,inverse_charge,dotProduct_comm,
    ← Matrix.mulVec_transpose,contact_transpose,Matrix.neg_mulVec,dotProduct_neg,
    Matrix.dotProduct_mulVec]

theorem contact_alternating (n : ℕ) (z : ℂ) :
    (z • contactForm n).toQuadraticMap =
      (0 : QuadraticForm ℂ (Test (Slot n))) - 0 := by
  ext u
  have h : contactForm n u u = 0 := by
    have ha := contact_flip u u
    apply (mul_eq_zero.mp (show (2:ℂ) * contactForm n u u = 0 by
      rw [two_mul,← sub_neg_eq_add,← ha,sub_self])).resolve_left
    norm_num
  change z • contactForm n u u = _
  rw [h,smul_zero,sub_zero]
  rfl

def wick (n : ℕ) (z : ℂ) : Bra (Slot n) ≃ₗ[ℂ] Bra (Slot n) :=
  CliffordAlgebra.changeFormEquiv (contact_alternating n z)

def chart (r : FixedRegulator) (z : ℂ) (P : SourcePolynomial r) : SourcePolynomial r :=
  fun U => wick r.geometry.n z (P U)

def composeChart (r : FixedRegulator) (P Q : SourcePolynomial r) : SourcePolynomial r :=
  chart r (-1) (chart r 1 P * chart r 1 Q)

def chartNorm (r : FixedRegulator) (μ : ℝ) (P : SourcePolynomial r) :=
  testNorm r μ (chart r 1 P)

end XuGap.Su2Construction
end
