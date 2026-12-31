import LatticeCharacter.LowPair
import LatticeGap.Checks.Color

/-! Averaging over four adjoint colour rotations kills every one-letter word. The defect commutes with colour. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry
open XuGap.ActualFiniteSU2OverlapU01
open scoped ComplexConjugate Matrix
open LatticeDag LatticeDag.OneMap Recon.Quarter
namespace LatticeCharacter

def colours : Raw →ₗ[ℂ] Raw := LinearMap.id + (turn (halfTurn 0)).toLinearMap +
  (turn (halfTurn 1)).toLinearMap + (turn (halfTurn 2)).toLinearMap

/-- The single-letter calculation of LatticeGap.raw_five works without any derivative cutoff. -/
theorem colour_one (x : Letter) (a : Fin 3) : colours (word [(x,a)]) = 0 := by
  have t : ∀ c, turn (halfTurn c) (FreeAlgebra.ι ℂ (x,a)) =
      (if a = c then (1 : ℂ) else -1) • FreeAlgebra.ι ℂ (x,a) := by
    intro c
    simp only [turn,FreeAlgebra.lift_ι_apply,adj_halfTurn]
    rw [Finset.sum_eq_single a]
    · split_ifs <;> simp_all
    · intro b _ hb
      rw [if_neg hb.symm]; simp
    · simp
  change word [(x,a)] + turn _ (word [(x,a)]) + turn _ (word [(x,a)]) +
    turn _ (word [(x,a)]) = 0
  simp only [word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,t]
  fin_cases a <;> simp

theorem defect_turn (u : SU2) (P : Raw) : defect (turn u P) = turn u (defect P) := by
  simp only [defect_eq,map_smul,map_sub,LatticeCharacter.turn_quarter,
    inversion,AlgHom.comp_apply,Recon.Quarter.turn_quarter,turn_par]

theorem defect_colours (P : Raw) : defect (colours P) = colours (defect P) := by
  simp only [colours,LinearMap.add_apply,LinearMap.id_apply,AlgHom.toLinearMap_apply,
    map_add,defect_turn]

end LatticeCharacter

#print axioms LatticeCharacter.colour_one
#print axioms LatticeCharacter.defect_turn
#print axioms LatticeCharacter.defect_colours
