import SectorFourth.Pairing
import SectorFourth.IndexSum

/-! The two point readings after summing over all three colours. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate
variable {k : ℕ}

theorem one_colour (i j : Site) (a b : Colour) :
    (∏ l : Fin 2, sign (![i,j] l)) * wickValue axis (fixedWord ![i,j] ![a,b]) =
      if a = b ∧ plus i ≠ plus j then 1 / ((i.val : ℂ) - (j.val : ℂ))^6 else 0 := by
  rw [pair_value,Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,edge]
  split
  · next h =>
      rw [div_pow,← pow_mul]
      cases hi : plus i <;> cases hj : plus j <;>
        norm_num [hi,hj,sign] at h ⊢
  · simp

theorem pair_sum (i j : Site) :
    direct (bilinear ![i,j]) axis =
      if plus i ≠ plus j then 3 / ((i.val : ℂ) - (j.val : ℂ))^6 else 0 := by
  rw [direct_axis,colour_two]
  simp_rw [one_colour]
  by_cases h : plus i = plus j
  · simp [h]
  · simp [h,Colour]
    ring

#print axioms SectorFourth.one_colour
#print axioms SectorFourth.pair_sum

end SectorFourth
end
