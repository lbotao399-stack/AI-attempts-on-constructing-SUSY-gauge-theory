import WeightTurn.Paired

/-! The product of the four given antilinear reflections, in the specified order, is exactly the two spatial half turns on raw polynomials and on labels. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

open LatticeDag.OneMap

theorem four_letters (u : Factor) :
    Symmetry.refl 3 (Symmetry.refl 2 (Symmetry.refl 1
      (Symmetry.refl 0 (FreeAlgebra.ι ℂ u)))) = inversion (FreeAlgebra.ι ℂ u) := by
  obtain ⟨⟨ds,a,b⟩|⟨ds,i⟩,c⟩ := u
  · simp only [refl_ι,reflFactor_curv,map_smulₛₗ,star_sign,map_mul,smul_smul,curvature]
    rw [sign_all,List.length_cons,List.length_cons,pow_succ,pow_succ]
    simp
  · rw [pair_act 0 1 _ pair01,map_smulₛₗ,map_smulₛₗ,map_smulₛₗ,map_smulₛₗ,
      pair_act 2 3 _ pair23]
    simp only [starRingEnd_apply,star_star]
    apply smul_right_injective Raw Complex.I_ne_zero
    dsimp only
    rw [spinor,rawQuarter_gen]
    simp only [smul_smul,factorPhase,letterPhase,←sign_all,←spin_line]
    congr 1
    ring

theorem four_raw (P : Raw) :
    Symmetry.refl 3 (Symmetry.refl 2 (Symmetry.refl 1 (Symmetry.refl 0 P))) =
      inversion P := by
  induction P using FreeAlgebra.induction with
  | grade0 z => simp only [refl_scalar,star_star,AlgHom.commutes]
  | grade1 u => exact four_letters u
  | add P Q a b => simp only [map_add,a,b]
  | mul P Q a b => simp only [refl_mul,map_mul,a,b]

theorem four_labels (V : Label) :
    lrefl 3 (lrefl 2 (lrefl 1 (lrefl 0 V))) = liftAll V := by
  obtain ⟨P,e⟩ := exists_raw V
  apply Subtype.ext
  rw [lrefl_mk _ _ _ (lrefl_mk _ _ _ (lrefl_mk _ _ _ (lrefl_mk _ _ _ e))),
    lift_all_mk _ _ e,four_raw]

end WeightTurn

#print axioms WeightTurn.four_letters
#print axioms WeightTurn.four_raw
#print axioms WeightTurn.four_labels
