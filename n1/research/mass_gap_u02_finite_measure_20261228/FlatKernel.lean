import XuGap.FlatClifford
import XuGap.Antiperiodic

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Project a flat Wilson zero onto the first antiperiodic axis
-/

open Matrix
open XuGap.ActualU1WilsonGapAlgebraU01 (WilsonFrame)
open XuGap.ActualU1WilsonFrameU01
open scoped ComplexOrder

variable {I : Type} [Fintype I]

theorem gram_pair (A B : Matrix I I ℂ) (v : I → ℂ) :
    star v ⬝ᵥ (star A * B) *ᵥ v = star (A *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
  rw [← mulVec_mulVec,dotProduct_mulVec,Matrix.star_eq_conjTranspose,vecMul_conjTranspose,star_star]

theorem gram_kernel (A B : Matrix I I ℂ)
    (h : star A * B + star B * A = star A * A + star A * A)
    (v : I → ℂ) (hb : B *ᵥ v = 0) : A *ᵥ v = 0 := by
  have t := congrArg (fun M : Matrix I I ℂ => star v ⬝ᵥ M *ᵥ v) h
  simp only [add_mulVec,dotProduct_add,gram_pair,hb,star_zero,dotProduct_zero,
    zero_dotProduct,add_zero] at t
  apply dotProduct_star_self_eq_zero.mp
  exact le_antisymm
    ((le_add_of_nonneg_right (dotProduct_star_self_nonneg (A *ᵥ v))).trans_eq t.symm)
    (dotProduct_star_self_nonneg _)

variable [DecidableEq I] [Nonempty I] (W : WilsonFrame I) (h : Flat W)
include h

theorem flat_gram (i : Fin 4) :
    star (term W i) * oddPart W + star (oddPart W) * term W i =
      star (term W i) * term W i + star (term W i) * term W i := by
  rw [term_star,odd_star,neg_mul,neg_mul,neg_mul,← neg_add,← neg_add]
  unfold oddPart
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply congrArg Neg.neg
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
  intro j _ hji
  rw [odd_clifford W h i j (Ne.symm hji),neg_add_cancel]

theorem flat_odd_kernel (v : I → ℂ) (hv : oddPart W *ᵥ v = 0) (i : Fin 4) :
    W.diff i *ᵥ v = 0 := by
  have t := gram_kernel _ _ (flat_gram W h i) v hv
  have s := congrArg (fun w => W.gamma i *ᵥ w) t
  simpa only [term,mulVec_mulVec,← mul_assoc,W.gammaSq,one_mul,mulVec_zero] using s

omit h in
theorem diff_zero_of_match (v : I → ℂ) (hv : W.H0 *ᵥ v = star W.H0 *ᵥ v) :
    oddPart W *ᵥ v = 0 := by
  rw [split_wilson,star_add,even_star,odd_star,add_mulVec,add_mulVec,neg_mulVec,
    add_right_inj] at hv
  funext i
  have hi : -((oddPart W *ᵥ v) i) = (oddPart W *ᵥ v) i := congrFun hv.symm i
  have q : (2:ℂ) * (oddPart W *ᵥ v) i = 0 := by rw [two_mul,← neg_eq_iff_add_eq_zero,hi]
  exact (mul_eq_zero.mp q).resolve_left (by norm_num)

omit h in
theorem flat_kernel {n : ℕ} [NeZero n] (e : Even n) (v : Slot n → ℂ)
    (hv : wilsonX 1 *ᵥ v = star (wilsonX 1) *ᵥ v) : v = 0 := by
  let F := actualWilsonFrame (1:Config n)
  exact flat_diff_kernel e v (flat_odd_kernel F (fun i j => flat_commute i j) v
    (diff_zero_of_match F v hv) 0)

#print axioms XuGap.OriginalMeasure.gram_pair
#print axioms XuGap.OriginalMeasure.gram_kernel
#print axioms XuGap.OriginalMeasure.flat_gram
#print axioms XuGap.OriginalMeasure.flat_odd_kernel
#print axioms XuGap.OriginalMeasure.diff_zero_of_match
#print axioms XuGap.OriginalMeasure.flat_kernel

end XuGap.OriginalMeasure
