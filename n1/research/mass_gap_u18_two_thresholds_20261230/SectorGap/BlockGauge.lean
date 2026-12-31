import SectorGap.BlockPieces
import SectorGap.QuarticRow

/-!
# Covariance for every degree

The change of color basis acts on insertions and contractions by
the same orthogonal rows. This gives covariance of the whole recursion
without an average over frames.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Symmetry
open SectorGap.LocalOrder.Quartic (rotated orthogonal)
namespace SectorGap.LocalOrder.Wick

variable (u : SU2)

def rotatedErase (p : Factor) : Raw →ₗ[ℂ] Raw :=
  ∑ b, rotated u p.2 b • erase (p.1,b)

theorem turned (p : Factor) : turn u (FreeAlgebra.ι ℂ p) =
    ∑ b, rotated u p.2 b • FreeAlgebra.ι ℂ (p.1,b) := by
  rw [turn,FreeAlgebra.lift_ι_apply]
  rfl

theorem rotate_one (p q : Factor) (P : Raw) :
    rotatedErase u p (FreeAlgebra.ι ℂ q * P) =
      (rotated u p.2 q.2 * metric p.1 q.1) • P +
        parity q.1 • (FreeAlgebra.ι ℂ q * rotatedErase u p P) := by
  simp only [rotatedErase,LinearMap.sum_apply,LinearMap.smul_apply,erase_cons,smul_add,
    Finset.sum_add_distrib]
  congr 1
  · simp [pairing,smul_smul,mul_ite,ite_smul]
  rw [Finset.mul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_smul_comm,smul_comm]

theorem rotate_two (p q : Factor) (P : Raw) :
    rotatedErase u p (turn u (FreeAlgebra.ι ℂ q) * P) =
      pairing p q • P + parity q.1 • (turn u (FreeAlgebra.ι ℂ q) * rotatedErase u p P) := by
  simp only [turned,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,rotate_one,smul_add,
    Finset.sum_add_distrib]
  congr 1
  · simp only [smul_smul,← Finset.sum_smul,← mul_assoc,← Finset.sum_mul,orthogonal]
    simp [pairing,ite_mul,eq_comm]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem erase_turn (p : Factor) (P : Raw) :
    rotatedErase u p (turn u P) = turn u (erase p P) := by
  suffices e : ∀ l, rotatedErase u p (turn u (word l)) = turn u (erase p (word l)) by
    induction mem_word P using Submodule.span_induction with
    | mem Q h => obtain ⟨l,rfl⟩ := h; exact e l
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add,ha,hb]
    | smul c a _ ha => simp only [map_smul,ha]
  intro l
  induction l with
  | nil => simp [word_nil,rotatedErase,erase,remove_one]
  | cons q l ih =>
    rw [word_cons,map_mul,rotate_two,ih,erase_cons,map_add,map_smul,map_smul,map_mul]

theorem rotated_correct (p : Factor) (P : Raw) :
    correct (turn u (FreeAlgebra.ι ℂ p) * P) =
      turn u (FreeAlgebra.ι ℂ p) * correct P + rotatedErase u p (correct P) := by
  simp only [turned,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,correct_cons,create,
    smul_add,Finset.sum_add_distrib,rotatedErase,LinearMap.sum_apply,LinearMap.smul_apply]

theorem correct_turn (P : Raw) : correct (turn u P) = turn u (correct P) := by
  suffices e : ∀ l, correct (turn u (word l)) = turn u (correct (word l)) by
    induction mem_word P using Submodule.span_induction with
    | mem Q h => obtain ⟨l,rfl⟩ := h; exact e l
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add,ha,hb]
    | smul c a _ ha => simp only [map_smul,ha]
  intro l
  induction l with
  | nil => rw [word_nil,map_one,show correct 1 = 1 from correct_word [],map_one]
  | cons p l ih =>
    rw [word_cons,map_mul,rotated_correct,ih,erase_turn,correct_cons,create,map_add,map_mul]

end SectorGap.LocalOrder.Wick

#print axioms SectorGap.LocalOrder.Wick.rotate_two
#print axioms SectorGap.LocalOrder.Wick.erase_turn
#print axioms SectorGap.LocalOrder.Wick.rotated_correct
#print axioms SectorGap.LocalOrder.Wick.correct_turn
