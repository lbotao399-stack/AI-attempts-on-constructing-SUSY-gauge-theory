import PairedWords.Anti
import PairedWords.MoveOrder

/-! The field-order CAR representation of the actual unscaled generators. The complementary part kills the bra. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory TwistedVacuum
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)

def col (b : Bool) (i : Slot n) : A := field F b i.1 i.2.1 i.2.2

def surplus (i : Slot n) : A := col F true i - col F false i

def readObs (b : Bool) : Obs n →ₐ[ℂ] A := FreeAlgebra.lift ℂ (col F b)

theorem read_slot (b : Bool) (i : Slot n) :
    readObs F b (FreeAlgebra.ι ℂ i) = col F b i :=
  FreeAlgebra.lift_ι_apply _ _

theorem surplus_kills (h : Filled F occupation) (i : Slot n) (X : A) :
    F.vacuum (surplus F i * X) = 0 := by
  rcases i with ⟨x,j,c⟩
  by_cases e : j.val < 2
  · have z := h.left (false,x,j,c) (by simp [occupation,e]) X
    simp [surplus,col,field,spinor,takeD,takeC,e,smul_add,smul_mul_assoc,z]
  · have pe : ¬ (partner j).val < 2 := by
      revert j; decide
    have z := h.left (true,x,partner j,c) (by simp [occupation,pe]) X
    simp [surplus,col,field,spinor,takeD,takeC,e,smul_add,smul_mul_assoc,z]

theorem ac_col (h : Filled F occupation) (b : Bool) (i j : Slot n) :
    ac (col F b i) (col F b j) = 0 := ac_field h _ _ _ _ _ _ _

#print axioms PairedWords.col
#print axioms PairedWords.surplus
#print axioms PairedWords.readObs
#print axioms PairedWords.read_slot
#print axioms PairedWords.surplus_kills
#print axioms PairedWords.ac_col

end PairedWords
end
