import TargetLocalPairMass.Diagonal

/-! The charge and reality symmetries along the straight homotopy from the identity. -/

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
variable (cut : Paper.Lattice N) (U : GaugeField N)
def pencil (h : Slot N → ℝ) (s : ℝ) : FieldOp N :=
  massive cut U (1-s) + s • slotMass h

theorem start (h : Slot N → ℝ) : pencil cut U h 0 = 1 := by
  simp [pencil,massive_one]

theorem finish (h : Slot N → ℝ) : pencil cut U h 1 = overlap cut U + slotMass h := by
  simp [pencil,massive]

theorem pencil_charge (g : Regular U) (h : Slot N → ℝ) (s : ℝ) :
    (pencil cut U h s)ᵀ * onSpin chargeConj = onSpin chargeConj * pencil cut U h s := by
  rw [pencil,transpose_add,transpose_smul,slot_diag,add_mul,mul_add,
    smul_mul_assoc,mul_smul_comm,massive_transpose cut U g,slot_charge]

theorem pencil_conjugation (g : Regular U) (h : Slot N → ℝ) (s : ℝ) :
    onSpin realForm * (pencil cut U h s).map star =
      pencil cut U h s * onSpin realForm := by
  have m : (pencil cut U h s).map star =
      (massive cut U (1-s)).map star + s • slotMass h := by
    conv_rhs => rw [← slot_real h]
    ext i j
    simp [pencil]
  rw [m,pencil,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
    massive_conj cut U g,slot_conjugation]

theorem pencil_continuous (h : Slot N → ℝ) : Continuous (pencil cut U h) := by
  unfold pencil massive
  fun_prop

end
end TargetLocalPairMass

#print axioms TargetLocalPairMass.pencil
#print axioms TargetLocalPairMass.start
#print axioms TargetLocalPairMass.finish
#print axioms TargetLocalPairMass.pencil_charge
#print axioms TargetLocalPairMass.pencil_conjugation
#print axioms TargetLocalPairMass.pencil_continuous
