import WeightTurn.Symmetric
import WeightTurn.Invert

/-! Every signed plane turn, including its action on the derivative indices of a covariant letter, commutes with the exact weight block. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

theorem plane (a b : Fin 4) (P : Raw) :
    D (quarter a b P) = quarter a b (D P) := by
  induction P using FreeAlgebra.induction with
  | grade0 _ => simp only [AlgHom.commutes]
  | grade1 p =>
    rw [quarter_ι,D,on_letter,map_smul,quarter_ι]
    obtain ⟨⟨ds,c,d⟩ | ⟨ds,i⟩,f⟩ := p
    · simp only [qFactor,map_smul,on_letter,Letter.weight,List.length_map]
      exact smul_comm ..
    · simp only [qFactor,map_smul,map_sum,on_letter,Letter.weight,List.length_map]
      rw [smul_comm ((2:ℂ)^(3 + 2 * ds.length)) (sign b ds)]
      congr 1
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm ..
  | add _ _ g h => rw [map_add,map_add,g,h,map_add,map_add]
  | mul _ _ g h => rw [map_mul,map_mul,g,h,map_mul,map_mul]

theorem spatial (a b : Fin 4) (m : ℕ) (P : Raw) :
    piece m (quarter a b P) = quarter a b (piece m P) :=
  intertwine (quarter a b).toLinearMap (plane a b) m P

theorem opposite (m : ℕ) (P : Raw) :
    piece m (inversion P) = inversion (piece m P) := by
  simp only [inversion,AlgHom.comp_apply,spatial]

end WeightTurn

#print axioms WeightTurn.plane
#print axioms WeightTurn.spatial
#print axioms WeightTurn.opposite
