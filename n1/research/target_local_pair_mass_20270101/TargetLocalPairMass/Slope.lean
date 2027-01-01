import TargetLocalPairMass.Orientation

/-! Read the coefficient of an affine function nonnegative along the positive real axis. -/

namespace TargetLocalPairMass
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
open TargetBilinearContacts
theorem slope {a b : ℂ} (k : ∀ t : ℝ, 0 ≤ t → 0 ≤ a + ↑t * b) : 0 ≤ b := by
  have l : 0 ≤ a := by simpa using k 0 le_rfl
  have r : 0 ≤ a + b := by simpa using k 1 zero_le_one
  obtain ⟨h,u⟩ := Complex.nonneg_iff.mp l
  have e := (Complex.nonneg_iff.mp r).2
  rw [Complex.add_im,←u,zero_add] at e
  refine Complex.nonneg_iff.mpr ⟨?_,e⟩
  by_contra! g
  have bn : 0 < -b.re := neg_pos.mpr g
  have t := (Complex.nonneg_iff.mp (k ((a.re+1)/(-b.re)) (by positivity))).1
  have j : ((a.re+1)/(-b.re))*b.re = -(a.re+1) := by
    have w := div_mul_cancel₀ (a.re+1) bn.ne'
    rw [mul_neg] at w
    exact neg_eq_iff_eq_neg.mp w
  rw [Complex.add_re,Complex.re_ofReal_mul,j] at t
  linarith

theorem quotient {D : FieldOp N} (a : Dᵀ * onSpin chargeConj = onSpin chargeConj * D) :
    berezin (gaussian (onSpin chargeConj * D)) / massIntegral N = oriented D := by
  rw [oriented,div_eq_div_iff mass_ne charge_ne]
  exact gaussian_pfaffian_real_charge_nonnormal (pairs N) _ D
    (by rw [spin_conj,charge_conj]) field_square a

end
end TargetLocalPairMass

#print axioms TargetLocalPairMass.slope
#print axioms TargetLocalPairMass.quotient
