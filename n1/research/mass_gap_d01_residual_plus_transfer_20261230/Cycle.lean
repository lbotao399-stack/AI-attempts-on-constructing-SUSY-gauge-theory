import MassLift.Averaging

/-! A cyclic color rotation and projection onto equal colors. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
open scoped ContDiff

theorem cycle_exists : ∃ u : SU2, fundamental u =
    !![⟨1/2,1/2⟩,⟨1/2,1/2⟩;⟨-(1/2),1/2⟩,⟨1/2,-(1/2)⟩] := by
  apply XuGap.ActualSU2HaarU01.mat_surjective_special
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
      apply Complex.ext <;> norm_num
  · rw [Matrix.det_fin_two]
    apply Complex.ext <;> norm_num

def cycleColor : SU2 := cycle_exists.choose

theorem adj_cycle (a b : Fin 3) :
    adjColor cycleColor a b = if b = a + 1 then 1 else 0 := by
  rw [cycleColor, adj_rotR (p := 1/2) (q := 1/2) (r := 1/2) (s := 1/2) cycle_exists.choose_spec]
  fin_cases a <;> fin_cases b <;> norm_num [rotR] <;> rfl

theorem advance (x : Letter) (a : Fin 3) :
    turn cycleColor (FreeAlgebra.ι ℂ (x,a)) = FreeAlgebra.ι ℂ (x,a+1) := by
  simp only [turn, FreeAlgebra.lift_ι_apply, adj_cycle]
  rw [Finset.sum_eq_single (a+1)]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem rotate_half (c : Fin 3) (x : Letter) (a : Fin 3) :
    turn (halfTurn c) (FreeAlgebra.ι ℂ (x,a)) =
      (if a = c then (1 : ℂ) else -1) • FreeAlgebra.ι ℂ (x,a) := by
  simp only [turn, FreeAlgebra.lift_ι_apply, adj_halfTurn]
  rw [Finset.sum_eq_single a]
  · split_ifs <;> simp_all
  · intro b _ hb
    rw [if_neg hb.symm]
    simp
  · simp

theorem equal_color (x y : Letter) (a b : Fin 3) :
    four (word [(x,a),(y,b)]) =
      if a = b then (4 : ℂ) • word [(x,a),(y,b)] else 0 := by
  simp only [four_apply, word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, map_mul, rotate_half]
  fin_cases a <;> fin_cases b <;> simp <;> module

#print axioms MassLift.cycle_exists
#print axioms MassLift.cycleColor
#print axioms MassLift.adj_cycle
#print axioms MassLift.advance
#print axioms MassLift.rotate_half
#print axioms MassLift.equal_color

end MassLift
end
