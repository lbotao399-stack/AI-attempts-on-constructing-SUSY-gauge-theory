import TargetBilinearContacts.Final
import Step08GaussianPfaffianNonnormal

/-! Independent real parameters on the ordered charge pairs. -/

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
abbrev Slot (N : ℕ+) := Paper.Lattice N × Fin 3 × Bool

def slotMass (h : Slot N → ℝ) : FieldOp N :=
  Matrix.diagonal fun j => (h ((pairs N).symm j).1 : ℂ)

theorem slot_diag (h : Slot N → ℝ) :
    (slotMass h)ᵀ = slotMass h := Matrix.diagonal_transpose _

theorem slot_real (h : Slot N → ℝ) :
    (slotMass h).map star = slotMass h := by
  ext i j
  by_cases e : i = j <;> simp [slotMass,e]

theorem slot_charge (h : Slot N → ℝ) :
    slotMass h * onSpin chargeConj = onSpin chargeConj * slotMass h := by
  ext i j
  obtain ⟨⟨x,b⟩,rfl⟩ := (pairs N).surjective i
  obtain ⟨⟨y,t⟩,rfl⟩ := (pairs N).surjective j
  rw [slotMass, diagonal_mul, mul_diagonal, charge_pairing, pairing_apply]
  by_cases e : x = y
  · subst y
    simp only [Equiv.symm_apply_apply]
    exact mul_comm _ _
  · simp [e]

theorem slot_conjugation (h : Slot N → ℝ) :
    onSpin realForm * slotMass h = slotMass h * onSpin realForm := by
  ext ⟨x,i,a⟩ ⟨y,j,b⟩
  rw [slotMass, mul_diagonal, diagonal_mul]
  by_cases u : x = y
  · subst y
    by_cases v : a = b
    · subst b
      fin_cases i <;> fin_cases j <;> simp [onSpin,pairs,realForm]
    · simp [onSpin, Matrix.one_apply, v]
  · simp [onSpin,u]

end
end TargetLocalPairMass

#print axioms TargetLocalPairMass.Slot
#print axioms TargetLocalPairMass.slotMass
#print axioms TargetLocalPairMass.slot_diag
#print axioms TargetLocalPairMass.slot_real
#print axioms TargetLocalPairMass.slot_charge
#print axioms TargetLocalPairMass.slot_conjugation
