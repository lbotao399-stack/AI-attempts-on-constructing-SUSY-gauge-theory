import XuGap.ActualU2FieldColumn
import ActualFirstRawToCenteredPaired432
import Mathlib.Tactic

/-! Exact original whole-centered contact has coefficient modulus ≤1,
not the different antisymmetrized comparison ±1/2. Every basis
contraction uses a single actual partner. This source pins the
fixed-order volume independent contact bound. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open CliffordAlgebra
open XuGap.ActualU2PairParticleHole XuGap.ActualU2LinearParticleHole
open XuGap.ActualU2FieldExteriorRepresentation XuGap.ActualU2FieldColumn
variable {p:ℕ}

theorem actualCenteredContactBasisCap432 (plus:Fin p→Bool)(i j:PairSlot p):
    ‖contactB plus (basisVec i) (basisVec j)‖≤1:=by
  rw [contactB_basis_proj]
  change ‖(chirSign (plus i.1)*pairSign i.2)*basisVec j (partner i)‖≤1
  rcases i with ⟨a,b⟩
  fin_cases b <;> cases h:plus a <;>
    simp [chirSign,pairSign,basisVec,Pi.single_apply] <;>
    split <;> simp

theorem actualCenteredContactBasisOnlyPartner432
    (plus:Fin p→Bool)(i j:PairSlot p)(h:j≠partner i):
    contactB plus (basisVec i) (basisVec j)=0:=by
  rw [contactB_basis_proj]
  change (chirSign (plus i.1)*pairSign i.2)*basisVec j (partner i)=0
  simp [basisVec,Pi.single_apply,Ne.symm h]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualCenteredContactBasisCap432
