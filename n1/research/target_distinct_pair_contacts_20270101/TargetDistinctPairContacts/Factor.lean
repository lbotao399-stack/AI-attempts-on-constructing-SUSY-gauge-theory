import TargetDistinctPairContacts.Projection

/-! An affine change of variables away from t = 0. Distinctness prevents adding the same slot twice. -/

namespace TargetDistinctPairContacts
open YM.CF Filter
open Paper hiding factors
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
theorem switches_cons (q : Slot N) (l : List (Slot N)) (h : q ∉ l) (a : ℝ) :
    switches (q::l) a = switches l a + Pi.single q a := by
  funext i
  by_cases k : i = q
  · subst i
    simp [switches,h]
  · simp [switches,k]

theorem factor (D : FieldOp N) (l : List (Slot N)) (t : ℝ) (ht : t ≠ 0) :
    switched D l t = gate l t * (D + slotMass (switches l (-t⁻¹))) := by
  rw [switched,mul_add]
  congr 1
  ext i j
  rw [gate,diagonal_mul,slotMass,slotMass]
  by_cases a : i = j
  · subst j
    by_cases z : ((pairs N).symm i).1 ∈ l <;> simp [switches,z,ht]
  · simp [a]

theorem one_factor (q : Slot N) {t : ℝ} (ht : t ≠ 0) :
    mark q t = (-(t : ℂ)) • (1 + ((-t⁻¹ : ℝ) : ℂ) • letter q) := by
  rw [smul_add,smul_smul,Complex.ofReal_neg,Complex.ofReal_inv,neg_mul_neg,
    mul_inv_cancel₀ (by exact_mod_cast ht),one_smul,neg_smul,mark]
  abel

end
end TargetDistinctPairContacts

#print axioms TargetDistinctPairContacts.switches_cons
#print axioms TargetDistinctPairContacts.factor
#print axioms TargetDistinctPairContacts.one_factor
