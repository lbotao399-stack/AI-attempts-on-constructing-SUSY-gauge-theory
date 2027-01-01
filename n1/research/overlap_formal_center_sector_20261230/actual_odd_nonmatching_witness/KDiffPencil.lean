import KDiffGap
import KDiffGram

/-! Shearing one hop by a unitary whose real part is another direction's
kinetic complement. The two hops can fail to commute. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
noncomputable section
open YM YM.CF
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

theorem K_delta (W V : WilsonFrame I) (i : Axis) (U : Op I)
    (unit : U ∈ unitary _) (ch : W.chir = V.chir) (g : W.gamma = V.gamma)
    (at_i : W.T i = U * V.T i) (fixed : ∀ k, k ≠ i → W.T k = V.T k)
    (comm : Switch U (V.T i) (1/60)) :
    (W.H-V.H)*(W.H-V.H) ≤ (2:ℝ) • (1-hermPart U) + (1/30:ℝ) • (1:Op I) := by
  have d : W.H0 - V.H0 = W.inc i - V.inc i := by
    rw [WilsonFrame.H0,WilsonFrame.H0,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    intro k _ h
    simp only [WilsonFrame.inc,WilsonFrame.lap,WilsonFrame.diff,g,fixed k h,sub_self]
  let X := W.T i - V.T i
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
  have e : X = U*V.T i - V.T i := by simp only [X,at_i]
  have m : ‖formGram X - X * star X‖ ≤ 1/30 := by
    rw [e]
    exact K_gram_switch _ _ unit (V.shiftU i) comm
  calc
    _ = formGram (W.H-V.H) := by rw [formGram,b]
    _ ≤ X * star X + (1/30:ℝ) • (1:Op I) := by
      rw [k,formGram_iso _ _ (by rw [V.chirSA.star_eq,V.chirSq]),r]
      exact K_gram_bound _ _ (V.gammaSA i).star_eq (V.gammaSq i) c m
    _ = _ := by rw [e,(K_gram_defect _ _ unit (V.shiftU i)).1]

theorem K_pencil (W V : WilsonFrame I) (i j : Axis) (U : Op I)
    (unit : U ∈ unitary _) (lap : 1-hermPart U = V.lap j) (ne : i ≠ j)
    (ch : W.chir = V.chir) (g : W.gamma = V.gamma)
    (at_i : W.T i = U * V.T i) (fixed : ∀ k, k ≠ i → W.T k = V.T k)
    (comm : Switch U (V.T i) (1/60))
    (a : (9/10:ℝ) • (1:Op I) ≤ W.H*W.H) (b : (9/10:ℝ) • (1:Op I) ≤ V.H*V.H) :
    (W.chir * (1-W.overlap)).trace = (V.chir * (1-V.overlap)).trace := by
  have keep : W.lap j = V.lap j := by
    rw [WilsonFrame.lap,WilsonFrame.lap,fixed j ne.symm]
  have δ := K_delta W V i U unit ch g at_i fixed comm
  rw [lap] at δ
  have t := smul_le_smul_of_nonneg_right (by norm_num : (97/120:ℝ) ≤ 9/10)
    (zero_le_one : (0:Op I) ≤ 1)
  exact K_trace W V j ch keep (t.trans a) (t.trans b) δ

#print axioms K_delta
#print axioms K_pencil
end Actual1655.EvenFlux
