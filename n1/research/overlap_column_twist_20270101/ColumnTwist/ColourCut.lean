import ColumnTwist.Colour

/-! Pull the adjoint colour rotation through each marked single contraction. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
open XuGap.ActualFiniteSU2OverlapU01
namespace ColumnTwist

variable (C : Factor → Factor → ℂ) (u : SU2) (p q : Factor)

theorem rotated_slot (q : Factor) :
    LatticeGap.turn u (FreeAlgebra.ι ℂ q) =
      ∑ j, weight u q j • FreeAlgebra.ι ℂ ((q.1,j) : Factor) := turn_ι u q

theorem at_colour (i : Fin 3) (V : Raw) :
    partialPair C (p.1,i) (LatticeGap.turn u (FreeAlgebra.ι ℂ q) * V) =
      (∑ j, weight u q j * C (p.1,i) (q.1,j)) • V +
      switch p q • (LatticeGap.turn u (FreeAlgebra.ι ℂ q) * partialPair C (p.1,i) V) := by
  rw [rotated_slot,Finset.sum_mul,map_sum,Finset.sum_smul,Finset.sum_mul,Finset.smul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_assoc,map_smul,differentiate,smul_add,smul_smul,smul_mul_assoc,
    smul_comm _ (switch (p.1,i) (q.1,j))]
  rfl

theorem eval_cut (V : Raw) :
    rotateCut C u p V = ∑ i, weight u p i • partialPair C (p.1,i) V := by
  simp [rotateCut,LinearMap.sum_apply]

theorem joint {C : Factor → Factor → ℂ} (h : Invariant C) (V : Raw) :
    rotateCut C u p (LatticeGap.turn u (FreeAlgebra.ι ℂ q) * V) =
    C p q • V + switch p q • (LatticeGap.turn u (FreeAlgebra.ι ℂ q) * rotateCut C u p V) := by
  rw [eval_cut,eval_cut,← h u p q,Finset.sum_smul,Finset.mul_sum,Finset.smul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [at_colour,smul_add,smul_smul,smul_comm _ (switch p q),mul_smul_comm,Finset.mul_sum]

end ColumnTwist

#print axioms ColumnTwist.rotated_slot
#print axioms ColumnTwist.at_colour
#print axioms ColumnTwist.eval_cut
#print axioms ColumnTwist.joint
