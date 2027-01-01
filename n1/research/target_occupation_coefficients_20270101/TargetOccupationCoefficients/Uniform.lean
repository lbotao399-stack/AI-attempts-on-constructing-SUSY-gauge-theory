import TargetOccupationCoefficients.Expansion

/-! Switching every pair and scaling by z recovers the very same uniformly massive overlap matrix. -/

namespace TargetOccupationCoefficients
open YM.CF Filter
open Paper hiding factors word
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
open TargetLocalPairMass
open TargetDistinctPairContacts
open Polynomial
theorem switched_all (D : FieldOp N) (t : ℝ) :
    switched D (roster N) t = (-(t : ℂ)) • D + 1 := by
  have a : gate (roster N) t = (-(t : ℂ)) • (1 : FieldOp N) := by
    ext i j
    by_cases k : i = j <;> simp [gate,complete,k]
  have b : slotMass (switches (roster N) 1) = 1 := by
    ext i j
    by_cases k : i = j <;> simp [slotMass,switches,complete,Matrix.one_apply,k]
  rw [switched,a,b,smul_mul_assoc,one_mul]

theorem on_uniform (cut : Paper.Lattice N) (U : GaugeField N) {z : ℝ} (h : z ≠ 0) :
    (z : ℂ) • switched (overlap cut U) (roster N) (1-z⁻¹) = massive cut U z := by
  have e : (z : ℂ) * -(((1-z⁻¹ : ℝ) : ℂ)) = ((1-z:ℝ) : ℂ) := by
    push_cast
    rw [mul_neg,mul_sub,mul_one,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h),neg_sub]
  rw [switched_all,smul_add,smul_smul,e,Complex.coe_smul,Complex.coe_smul,massive,add_comm]

theorem uniform_square (cut : Paper.Lattice N) (U : GaugeField N) (g : Regular U)
    {z : ℝ} (h : z ≠ 0) :
    TargetDistinctPairContacts.cofactor (overlap cut U) (seriesWord (roster N) z) ^ 2 =
      gluinoIntegral cut U z 0 ^ 2 := by
  have a (D : FieldOp N) (X : Grassmann N) (u : ℂ) :
      TargetDistinctPairContacts.cofactor D (u • X) =
        u * TargetDistinctPairContacts.cofactor D X := by
    rw [TargetDistinctPairContacts.cofactor,TargetDistinctPairContacts.cofactor,
      mul_smul_comm,map_smul,smul_eq_mul,mul_div_assoc]
  rw [rescale _ (unique N) h,a,mul_pow,
    TargetDistinctPairContacts.square _ (overlap_transpose cut U g) _ (unique N),
    gluino_sq cut U g,← on_uniform cut U h,Matrix.det_smul,twice,pow_mul]

end
end TargetOccupationCoefficients

#print axioms TargetOccupationCoefficients.switched_all
#print axioms TargetOccupationCoefficients.on_uniform
#print axioms TargetOccupationCoefficients.uniform_square
