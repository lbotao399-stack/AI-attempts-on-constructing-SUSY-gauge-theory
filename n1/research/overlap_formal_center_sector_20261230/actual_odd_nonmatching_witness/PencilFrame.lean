import PencilTrace

/-! The kinetic hypotheses and the trace normalization for Wilson frames. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.CF
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux
variable {I : Type} [Fintype I] [DecidableEq I]

theorem pencil_real (W : WilsonFrame I) (i : Axis) :
    W.lap i - 1 ≤ hermPart (W.chir * W.H) := by
  have e : W.lap i ≤ ∑ j, W.lap j := Finset.single_le_sum (f:=W.lap)
    (fun j _ => W.lap_nonneg j) (Finset.mem_univ i)
  rw [scalarLap_formula] at e
  rw [WilsonFrame.H,← mul_assoc,W.chirSq,one_mul,hermPart,sub_le_iff_le_add,add_comm]
  exact e

theorem pencil_overlap (W : WilsonFrame I) :
    W.chir * (1-W.overlap) = (1/2:ℝ) • (W.chir - polarity W.H) := by
  rw [WilsonFrame.overlap,mul_sub,mul_one,Matrix.mul_smul,mul_add,mul_one,
    ← mul_assoc,W.chirSq,one_mul]
  module

variable [Nonempty I]

theorem pencil_safe (W : WilsonFrame I) (a : (4/5:ℝ) • (1:Op I) ≤ W.H*W.H) : Safe W.H := by
  refine ⟨W.selfadjoint,W.bounded.trans (by norm_num),?_⟩
  rw [sq]
  exact le_trans (smul_le_smul_of_nonneg_right (by norm_num : (1/2:ℝ) ≤ 4/5) zero_le_one) a

theorem pencil_frame (W V : WilsonFrame I) (i : Axis)
    (same : W.chir = V.chir) (lap : W.lap i = V.lap i)
    (a : (4/5:ℝ) • (1:Op I) ≤ W.H*W.H) (b : (4/5:ℝ) • (1:Op I) ≤ V.H*V.H)
    (δ : (W.H-V.H)*(W.H-V.H) = (2:ℝ) • W.lap i) :
    (W.chir * (1-W.overlap)).trace = (V.chir * (1-V.overlap)).trace := by
  have r : W.lap i - 1 ≤ hermPart (W.chir*V.H) := by
    rw [same,lap]
    exact pencil_real V i
  have e := pencil_trace W.H V.H W.chir (W.lap i) (pencil_safe W a)
    (pencil_safe V b) W.chirSA W.chirSq a b (pencil_real W i) r δ.le
  rw [pencil_overlap,pencil_overlap,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_sub,
    Matrix.trace_sub,same,e]

#print axioms pencil_real
#print axioms pencil_overlap
#print axioms pencil_safe
#print axioms pencil_frame
end Actual1655.EvenFlux
