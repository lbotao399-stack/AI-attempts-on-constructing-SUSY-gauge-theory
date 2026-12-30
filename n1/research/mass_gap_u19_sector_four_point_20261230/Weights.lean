import SectorFourth.Quartet

/-! Contributions of the disjoint pairings and their common diagonal. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate
variable {k : ℕ}

theorem plus0 : plus 0 = true := rfl
theorem plus1 : plus 1 = false := rfl
theorem plus2 : plus 2 = true := rfl
theorem plus3 : plus 3 = false := rfl
theorem val0 : (0:Site).val = 0 := rfl
theorem val1 : (1:Site).val = 1 := rfl
theorem val2 : (2:Site).val = 2 := rfl
theorem val3 : (3:Site).val = 3 := rfl

def weights (a b c d : Colour) : ℂ :=
  (if a = b ∧ c = d then 1 else 0) +
  (if a = d ∧ b = c then 1 / 729 else 0) +
  (if a = b ∧ a = c ∧ a = d then 2 / 27 else 0)

theorem quartet_weight (a b c d : Colour) :
    (∏ j : Fin 4, sign (![0,1,2,3] j)) * wickValue axis (fixedWord ![0,1,2,3] ![a,b,c,d]) =
      weights a b c d := by
  rw [quartet_value,Fin.prod_univ_four]
  change sign 0 * sign 1 * sign 2 * sign 3 * _ = _
  norm_num [weights,edge,sign,plus0,plus1,plus2,plus3,val0,val1,val2,val3]
  by_cases hab : a = b <;> by_cases hcd : c = d <;>
    by_cases had : a = d <;> by_cases hbc : b = c <;>
    subst_vars <;> norm_num [*] at *

#print axioms SectorFourth.plus0
#print axioms SectorFourth.plus1
#print axioms SectorFourth.plus2
#print axioms SectorFourth.plus3
#print axioms SectorFourth.val0
#print axioms SectorFourth.val1
#print axioms SectorFourth.val2
#print axioms SectorFourth.val3
#print axioms SectorFourth.weights
#print axioms SectorFourth.quartet_weight

end SectorFourth
end
