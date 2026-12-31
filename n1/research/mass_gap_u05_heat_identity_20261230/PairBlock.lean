import ThermalWords.Partners

/-! Identifying the two endcaps as quadratic forms in mutually dual columns, retaining the field phase. -/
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
open XuGap.ActualU2SpinReality
variable {H : Op n}

def pairBlock (x : Slot n → A) (p : Site n) (c : Fin 3) :=
  x (p,0,c) * x (p,1,c) - x (p,2,c) * x (p,3,c)

def pairAll (x : Slot n → A) := ∑ p, ∑ c, pairBlock x p c

theorem cre_order (h : Filled F occupation) (i j : Slot n) :
    F.creation i * F.creation j = -(F.creation j * F.creation i) := by
  apply eq_neg_of_add_eq_zero_left
  simpa [letter,contraction] using h.car (true,i) (true,j)

theorem x_pair (p : Site n) (c : Fin 3) :
    col F false (p,0,c) = Complex.I • F.creation (p,1,c) ∧
    col F false (p,1,c) = -(Complex.I • F.creation (p,0,c)) ∧
    col F false (p,2,c) = Complex.I • F.removal (p,2,c) ∧
    col F false (p,3,c) = Complex.I • F.removal (p,3,c) := by
  simp [col,field,spinor,letter,takeD,takeC,
    show PairedWords.orientation 1 = -1 by rfl,show PairedWords.orientation 0 = 1 by rfl,
    show partner 0 = 1 by rfl,show partner 1 = 0 by rfl,show (3:Fin 4).val = 3 by rfl]

theorem y_pair (p : Site n) (c : Fin 3) :
    surplus F (p,0,c) = Complex.I • F.removal (p,0,c) ∧
    surplus F (p,1,c) = Complex.I • F.removal (p,1,c) ∧
    surplus F (p,2,c) = Complex.I • F.creation (p,3,c) ∧
    surplus F (p,3,c) = -(Complex.I • F.creation (p,2,c)) := by
  simp [surplus,col,field,spinor,letter,takeD,takeC,smul_add,
    show PairedWords.orientation 3 = -1 by rfl,show PairedWords.orientation 2 = 1 by rfl,
    show partner 2 = 3 by rfl,show partner 3 = 2 by rfl,show (3:Fin 4).val = 3 by rfl]

theorem initial_pair (h : Filled F occupation) (p : Site n) (c : Fin 3) :
    createPair F p c = pairBlock (surplus F) p c := by
  obtain ⟨a,b,d,e⟩ := y_pair F p c
  rw [createPair,pairBlock,a,b,d,e,mul_neg]
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,← pow_two,Complex.I_sq,neg_smul,one_smul]
  rw [cre_order F h (p,3,c)]
  abel

theorem insert_pair (h : Filled F occupation) (p : Site n) (c : Fin 3) :
    massPair F p c = -pairBlock (col F false) p c := by
  obtain ⟨a,b,d,e⟩ := x_pair F p c
  rw [massPair,pairBlock,a,b,d,e,mul_neg]
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,← pow_two,Complex.I_sq,neg_smul,one_smul]
  rw [cre_order F h (p,1,c)]
  abel

theorem initial_blocks (h : Filled F occupation) : initial F = pairAll (surplus F) := by
  simp only [initial,pairAll,initial_pair F h]

theorem mass_blocks (h : Filled F occupation) : insertion F = -pairAll (col F false) := by
  simp only [insertion,pairAll,insert_pair F h,Finset.sum_neg_distrib]

#print axioms ThermalWords.pairBlock
#print axioms ThermalWords.pairAll
#print axioms ThermalWords.cre_order
#print axioms ThermalWords.x_pair
#print axioms ThermalWords.y_pair
#print axioms ThermalWords.initial_pair
#print axioms ThermalWords.insert_pair
#print axioms ThermalWords.initial_blocks
#print axioms ThermalWords.mass_blocks

end ThermalWords
end
