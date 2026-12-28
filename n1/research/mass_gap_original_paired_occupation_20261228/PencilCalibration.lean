import XuGap.OriginalPairSign

/-!
# Exact calibration at a complete frame

Two column changes of determinant one suffice. The sign was fixed
along the two protected edges.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

open scoped ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem pairPencil_unit_det (C D : CBlock I) :
    (pairPencil C D 1).det = (pairPencil C 1 0).det := by
  let Y : CBlock (I ⊕ I) := fromBlocks (1 : CBlock I) 1 (-1) 0
  let T : CBlock (I ⊕ I) := fromBlocks (1 : CBlock I) 0 D 1
  have hy : Y.det = 1 := by
    unfold Y
    rw [det_fromBlocks_one₁₁,mul_one,zero_sub,neg_neg,det_one]
  have ht : T.det = 1 := by
    unfold T
    rw [det_fromBlocks_zero₁₂,det_one,one_mul]
  have he : pairPencil C D 1 = pairPencil C 1 0 * Y * T := by
    simp only [pairPencil,Y,T,fromBlocks_multiply,mul_one,neg_add_cancel,mul_zero,
      zero_mul,mul_neg,neg_neg,add_zero,zero_add,neg_zero]
    rw [add_comm (C * D)]
  rw [he,det_mul,det_mul,hy,ht,mul_one,mul_one]

theorem pairTrace_sq {N : ℕ} (o : I ≃ Fin N) (hn : 0 < N) {C D Z : CBlock I}
    (ha : (pairPencil C D Z)ᵀ = -pairPencil C D Z) :
    (pairTrace o C D Z)^2 = (pairPencil C D Z).det := by
  have hs : N*2 = N+N := by omega
  rw [pairTrace,slotWord_empty _ (by omega) hs,orderedPf_square,det_submatrix_equiv_self]
  rw [transpose_submatrix,ha]
  rfl

theorem gaugedPair_full (r : ActualU1FiniteRegulator) {D : Op r.geometry.n}
    (hd : pairShape D) : gaugedPair D 1 = 1 := by
  have h := pairShape_one r.geometry.n
  have hh : (gaugedPair D 1)^2 = 1 := by
    unfold gaugedPair
    rw [pairTrace_sq _ (slotCount_pos _) (hd.skew h),pairPencil_unit_det,
      ← pairTrace_sq (slotOrder _) (slotCount_pos _) (h.skew (pairShape_zero _))]
    change (gaugedPair (1 : Op r.geometry.n) 0)^2 = 1
    rw [gaugedPair_unit r,one_pow]
  rcases sq_eq_one_iff.mp hh with hh|hh
  · exact hh
  have hp := (Complex.pos_iff.mp (gaugedPair_edge r hd)).1
  rw [hh,Complex.neg_re,Complex.one_re] at hp
  norm_num at hp

end XuGap

#print axioms XuGap.pairPencil_unit_det
#print axioms XuGap.pairTrace_sq
#print axioms XuGap.gaugedPair_full
