import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace XuGap.NativeSchwartz
noncomputable section
/-- Exact removal of the extensive volume by the chessboard root:
d=M/2 in each of four axes. -/
theorem originalU06ChessboardSlab851 (M:ℕ) (hM:0<M) {A B C:ℝ}
    (_hA:0≤A) (hB:0≤B)
    (h: A^(M^4)≤Real.exp (C*((M:ℝ)/2)^4)*B^(M^4)) :
    A≤Real.exp (C/16)*B := by
  have hp : 0<M^4:=pow_pos hM _
  refine le_of_pow_le_pow_left₀ hp.ne' (by positivity) ?_
  rw [mul_pow,←Real.exp_nat_mul]
  convert h using 2
  push_cast
  ring

/-- Exact exponent re-registration of the original reflected column
moment for the fixed physical slab, before the dyadic norm estimate. -/
theorem originalU06SlabMoment851 (n:ℕ) {C K:ℝ}
    (hC:0<C) (ε:ℝ) (_h:0≤K) :
    C^((4:ℝ)*n*ε+2)*K^(2*n)=
      C^2*(C^(2*ε)*K)^(2*n) := by
  rw [Real.rpow_add hC,mul_pow,←Real.rpow_mul_natCast hC.le]
  have e:(2*ε:ℝ)*(↑(2*n):ℝ)=(4:ℝ)*↑n*ε:=by push_cast;ring
  rw [e]
  have h2 : C^(2:ℝ)=C^(2:ℕ) := by exact_mod_cast Real.rpow_natCast C 2
  rw [h2]
  ring

#print axioms originalU06ChessboardSlab851
#print axioms originalU06SlabMoment851
end
end XuGap.NativeSchwartz
