import WeightTurn.Radial

/-! The classical curvature square survives even the radial free tests. In particular it strictly extends doubled weight seven. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

theorem curvature_value (a : Fin 3) :
    line.curvature 0 1 0 a = if a = 0 then (2:ℂ) else 0 := by
  simp only [Smooth.curvature,derivativePot]
  fin_cases a <;> norm_num [Smooth.pot,line,vector,cross,Pi.single_apply]

theorem face_value : line.value face = algebraMap ℂ _ 4 := by
  simp only [face,map_sum,word_cons,word_nil,mul_one,map_mul,Smooth.value,
    FreeAlgebra.lift_ι_apply,Smooth.factor,Smooth.covs,List.foldr_nil,curvature_value]
  rw [Finset.sum_eq_single 0]
  · rw [if_pos rfl,← map_mul]
    norm_num
  · intro a _ e
    simp [e]
  · simp

theorem face_visible : plaquette ∉ freeNull := by
  intro e
  have q := free_poly.mp ((free_mk (V:=plaquette) (P:=face) rfl).mp e) line freeLine
  rw [face_value] at q
  exact (by norm_num : (4:ℂ) ≠ 0) ((algebraMap ℂ (Smooth.Grassmann line.size)).injective
    (q.trans (map_zero _).symm))

theorem genuine : plaquette ≠ 0 := fun e => face_visible (e.symm ▸ (zero_mem freeNull))

theorem new_at_eight : plaquette ∉ Label.dim 7 := by
  intro h
  exact genuine ((show part 8 plaquette = plaquette from pure_eight).symm.trans
    (part_zero h (by decide)))

end WeightTurn

#print axioms WeightTurn.curvature_value
#print axioms WeightTurn.face_value
#print axioms WeightTurn.face_visible
#print axioms WeightTurn.genuine
#print axioms WeightTurn.new_at_eight
