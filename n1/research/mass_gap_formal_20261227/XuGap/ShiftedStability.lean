import XuGap.GradeNormal
import XuGap.MinusRankTrace

/-!
# Small perturbations preserve the shifted rank

No inverse bound is used. The factor of two cancels in the
difference of the shifted projections, giving radius one.
-/

noncomputable section
open Matrix Module
open scoped Matrix.L2OpNorm
namespace XuGap

variable {I : Type} [Fintype I] [DecidableEq I] {P Q : CBlock I}

theorem close_projection_rank_le (hp : P * P = P) (he : ‖P-Q‖ < 1) :
    finrank ℂ (LinearMap.range P.mulVecLin) ≤ finrank ℂ (LinearMap.range Q.mulVecLin) := by
  let T := Q.mulVecLin.rangeRestrict.comp (LinearMap.range P.mulVecLin).subtype
  apply LinearMap.finrank_le_finrank_of_injective (f := T)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hz : Q *ᵥ (x : I → ℂ) = 0 := congrArg Subtype.val hx
  have hf : P *ᵥ (x : I → ℂ) = x := (block_projection hp).2 x x.property
  let e := EuclideanSpace.equiv I ℂ
  let v := e.symm (x : I → ℂ)
  have hu : (toEuclideanCLM (𝕜 := ℂ) (n := I)) (P-Q) v = v :=
    congrArg e.symm (show (P-Q) *ᵥ (x : I → ℂ) = x by rw [sub_mulVec,hz,hf,sub_zero])
  have ht := ((toEuclideanCLM (𝕜 := ℂ) (n := I)) (P-Q)).le_opNorm v
  rw [hu,← Matrix.cstar_norm_def] at ht
  have hv : v = 0 := by
    by_contra hv
    exact not_lt.mpr ht (mul_lt_of_lt_one_left (norm_pos_iff.mpr hv) he)
  exact Subtype.ext (congrArg e hv)

variable {n : ℕ} [NeZero n] {D K E L : CBlock (FullSlot n)}

theorem shifted_difference (D E : CBlock (FullSlot n)) :
    shiftedPlus D - shiftedPlus E = -(spinGrade n * (D - E)) := by
  simp only [shiftedPlus,shiftedChir,mul_sub,mul_one,Algebra.mul_smul_comm]
  module

theorem shifted_rank_stable (h : obeysGW D) (g : obeysGW E) (he : ‖D-E‖ < 1) :
    finrank ℂ (LinearMap.range (shiftedPlus D).mulVecLin) =
    finrank ℂ (LinearMap.range (shiftedPlus E).mulVecLin) := by
  have ht : ‖shiftedPlus D - shiftedPlus E‖ < 1 := by
    rw [shifted_difference,norm_neg]
    apply lt_of_le_of_lt (norm_mul_le _ _)
    rw [CStarRing.norm_of_mem_unitary (grade_unit n),one_mul]
    exact he
  exact le_antisymm (close_projection_rank_le h.shifted_square ht)
    (close_projection_rank_le g.shifted_square (by rwa [norm_sub_rev]))

theorem plusKernel.rank_stable (k : plusKernel D K) (h : chargedOverlap D)
    (l : plusKernel E L) (g : chargedOverlap E) (he : ‖D-E‖ < 1) :
    finrank ℂ (LinearMap.ker D.mulVecLin) = finrank ℂ (LinearMap.ker E.mulVecLin) :=
  Nat.add_left_cancel ((k.nullity h).symm.trans
    ((shifted_rank_stable h.gw g.gw he).trans (l.nullity g)))

end XuGap

#print axioms XuGap.close_projection_rank_le
#print axioms XuGap.shifted_difference
#print axioms XuGap.shifted_rank_stable
#print axioms XuGap.plusKernel.rank_stable
