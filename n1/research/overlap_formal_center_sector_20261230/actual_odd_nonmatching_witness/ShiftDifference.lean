import ShiftPencil

/-! Exact cost of inserting a commuting shift or its inverse once.
Both endpoints use the original Wilson coefficients. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

theorem pencil_delta (W V : WilsonFrame I) (i : Axis) (U : Op I)
    (unit : U ∈ unitary _) (comm : Commute U (V.T i))
    (ch : W.chir = V.chir) (g : W.gamma = V.gamma)
    (at_i : W.T i = U * V.T i)
    (fixed : ∀ j, j ≠ i → W.T j = V.T j) :
    (W.H-V.H)*(W.H-V.H) = (2:ℝ) • (1-hermPart U) := by
  have d : W.H0 - V.H0 = W.inc i - V.inc i := by
    rw [WilsonFrame.H0,WilsonFrame.H0,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    intro j _ h
    simp only [WilsonFrame.inc,WilsonFrame.lap,WilsonFrame.diff,g,fixed j h,sub_self]
  let X := W.T i - V.T i
  have normal : formGram X = (2:ℝ) • (1-hermPart U) ∧ X * star X = formGram X := by
    simp only [X,at_i]
    exact gram_shear _ _ unit (V.shiftU i) comm
  have c : Commute (V.gamma i) X :=
    (show Commute (V.gamma i) (W.T i) from by rw [← g]; exact W.spins i i).sub_right (V.spins i i)
  have r : W.inc i - V.inc i =
      -(1/2:ℝ) • (X + star X) + V.gamma i * ((1/2:ℝ) • (X - star X)) := by
    simp only [WilsonFrame.inc,WilsonFrame.lap,WilsonFrame.diff,g,X,star_sub,
      Matrix.mul_smul,mul_sub]
    module
  have k : W.H - V.H = V.chir * (W.inc i - V.inc i) := by
    rw [WilsonFrame.H,WilsonFrame.H,ch,← mul_sub,d]
  have b : star (W.H - V.H) = W.H - V.H := by
    rw [star_sub,W.selfadjoint.star_eq,V.selfadjoint.star_eq]
  calc
    _ = formGram (W.H-V.H) := by rw [formGram,b]
    _ = _ := by
      rw [k,formGram_iso _ _ (by rw [V.chirSA.star_eq,V.chirSq]),r,
        gram_normal_step _ _ (V.gammaSA i).star_eq (V.gammaSq i) c normal.2,normal.1]

theorem undo_delta (W : WilsonFrame I) (c : Commute (W.T 1) (W.T 2)) :
    let V := untwist W
    (V.H-W.H)*(V.H-W.H) = (2:ℝ) • V.lap 1 := by
  have h : Commute (star (W.T 1)) (W.T 2) := by
    have t := congrArg (fun X => star (W.T 1) * X * star (W.T 1)) c.eq
    rw [← mul_assoc,(W.shiftU 1).1,one_mul,mul_assoc,mul_assoc,(W.shiftU 1).2,mul_one] at t
    exact t.symm
  have q := pencil_delta (untwist W) W 2 _ (Unitary.star_mem (W.shiftU 1)) h rfl rfl rfl
    (fun j ne => by rw [untwist_T,if_neg ne])
  rw [hermPart,star_star,add_comm] at q
  exact q

theorem triangle_delta (W : WilsonFrame I) (c : Commute (W.T 1) (W.T 3)) :
    let V := untriangle W
    (V.H-W.H)*(V.H-W.H) = (2:ℝ) • V.lap 1 :=
  pencil_delta (untriangle W) W 3 _ (W.shiftU 1) c rfl rfl rfl
    (fun j ne => by rw [untriangle_T,if_neg ne])

#print axioms pencil_delta
#print axioms undo_delta
#print axioms triangle_delta
end Actual1655.EvenFlux
