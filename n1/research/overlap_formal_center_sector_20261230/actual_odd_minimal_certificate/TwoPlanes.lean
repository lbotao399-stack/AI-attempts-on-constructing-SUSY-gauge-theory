import SparseClient
import FormPlane
import FormConstants

/-! Assemble the two magnetic planes. The four other pairs commute
exactly, so their contributions to the square are nonnegative. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

def crossInc (W : WilsonFrame I) (i j : Axis) :=
  star (W.inc i) * W.inc j + star (W.inc j) * W.inc i

def spinPenalty (W : WilsonFrame I) (i j : Axis) :=
  formPair (topU W i) (planeJ W i j) (topV W j)

def bothPlanes (W : WilsonFrame I) := spinPenalty W 0 1 + spinPenalty W 2 3

theorem both_range (W : WilsonFrame I) :
    0 ≤ bothPlanes W ∧ bothPlanes W ≤ (4:ℝ) • (1:Op I) := by
  obtain ⟨a,b⟩ := plane_range W 0 1 (by decide)
  obtain ⟨c,d⟩ := plane_range W 2 3 (by decide)
  exact ⟨add_nonneg a c,(add_le_add b d).trans_eq (by module)⟩

theorem both_spin (W : WilsonFrame I) :
    spinSelector W - (2:ℝ) • scalarLap W ≤ bothPlanes W := by
  have h : scalarLap W = W.lap 0 + W.lap 1 + (W.lap 2 + W.lap 3) := by
    rw [scalarLap,← scalarLap_formula,Fin.sum_univ_four]
    abel
  rw [h,spinSelector,smul_add,add_sub_add_comm]
  exact add_le_add (plane_spin W 0 1 (by decide)) (plane_spin W 2 3 (by decide))

theorem cross_sum (W : WilsonFrame I) :
    W.H * W.H = 1 + (crossInc W 0 1 + crossInc W 2 3) +
      ((crossInc W 0 2 + crossInc W 0 3) + (crossInc W 1 2 + crossInc W 1 3)) := by
  rw [W.H_square,WilsonFrame.H0,Fin.sum_univ_four]
  simp only [crossInc,star_add,star_neg,star_one,add_mul,mul_add,neg_mul,mul_neg,one_mul,
    mul_one,W.self_inc]
  abel

variable [Nonempty I]

theorem cross_good (W : WilsonFrame I) (i j : Axis) (ne : i ≠ j)
    (h : W.T i * W.T j = W.T j * W.T i) : 0 ≤ crossInc W i j := by
  have c := W.cross_bound ne (Switch.fromCommute (show Commute (W.T i) (W.T j) from h))
  simpa only [crossInc,mul_zero,zero_smul,neg_zero] using c

def PairEstimate (W : WilsonFrame I) (i j : Axis) :=
  formA • spinPenalty W i j - (formB/2) • (1:Op I) ≤ crossInc W i j

theorem pair_lower (W : WilsonFrame I)
    (a : PairEstimate W 0 1) (b : PairEstimate W 2 3)
    (c : W.T 0 * W.T 2 = W.T 2 * W.T 0) (d : W.T 0 * W.T 3 = W.T 3 * W.T 0)
    (e : W.T 1 * W.T 2 = W.T 2 * W.T 1) (f : W.T 1 * W.T 3 = W.T 3 * W.T 1) :
    (967/1000:ℝ) • (1:Op I) + (15/1000:ℝ) • bothPlanes W ≤ W.H * W.H := by
  rw [cross_sum]
  apply le_add_of_le_of_nonneg _ (add_nonneg
    (add_nonneg (cross_good _ _ _ (by decide) c) (cross_good _ _ _ (by decide) d))
    (add_nonneg (cross_good _ _ _ (by decide) e) (cross_good _ _ _ (by decide) f)))
  have s := smul_le_smul_of_nonneg_right (by linarith [formB_bound] :
    (967/1000:ℝ) ≤ 1-formB) (zero_le_one : (0:Op I) ≤ 1)
  have t := smul_le_smul_of_nonneg_right formA_bounds.1 (both_range W).1
  apply (add_le_add s t).trans
  unfold PairEstimate at a b
  apply le_trans _ (add_le_add (le_refl (1:Op I)) (add_le_add a b))
  apply le_of_eq
  unfold bothPlanes
  module

#print axioms both_range
#print axioms both_spin
#print axioms cross_sum
#print axioms cross_good
#print axioms pair_lower
end Actual1655.EvenFlux
