import ThermalWords.Dilation

/-! Restoring every contact after a field rescaling. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)
open LatticeGap LatticeDag.Ordered
variable {r : ℂ}

theorem lower_partner (i : Fin 4) :
    (partner i).val < 2 ↔ i.val < 2 := by revert i; decide

theorem scaled_center (r : ℂ) (i : Slot n) :
    col (dilate F r) false i = r • col F false i := by
  rcases i with ⟨x,j,c⟩
  by_cases t : j.val < 2 <;>
    simp [col,field,spinor,dilated,weight,occupation,lower_partner,t,takeD,takeC,
      smul_smul,mul_comm r,mul_left_comm r,mul_assoc]

theorem scaled_full (r : ℂ) (i : Slot n) :
    col (dilate F r) true i = mixed F r i := by
  rcases i with ⟨x,j,c⟩
  by_cases t : j.val < 2 <;>
    simp [mixed,surplus,col,field,spinor,dilated,weight,occupation,lower_partner,t,takeD,takeC,
      smul_add,smul_smul,mul_comm r,mul_left_comm r,mul_assoc] <;> module

def polynomial (x : Slot n → A) : Obs n →ₐ[ℂ] A := FreeAlgebra.lift ℂ x

theorem contacts [NeZero n] (h : Filled F occupation) (hr : r ≠ 0) (P : Obs n) (K : A) :
    F.vacuum (polynomial (mixed F r) (order P) * K) =
      F.vacuum (polynomial (r • col F false) P * K) := by
  have t := contact_reading _ (dilate_filled F h hr) P K
  rw [readObs,readObs,funext (scaled_center F r),funext (scaled_full F r)] at t
  exact t

#print axioms ThermalWords.lower_partner
#print axioms ThermalWords.scaled_center
#print axioms ThermalWords.scaled_full
#print axioms ThermalWords.polynomial
#print axioms ThermalWords.contacts

end ThermalWords
end
