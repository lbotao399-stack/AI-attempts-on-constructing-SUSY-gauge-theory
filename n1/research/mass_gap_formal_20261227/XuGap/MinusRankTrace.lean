import XuGap.FullPlusMark
import Mathlib.LinearAlgebra.Trace

/-!
# Nullity by a signed trace with no spectral branch conventions

The first input is a pure plus kernel of unspecified dimension.
For the half overlap the result is minus half the trace of the
actual sign used by the lattice operator.
-/

noncomputable section
open Matrix Module
open scoped Kronecker
namespace XuGap

theorem projection_rank_trace {I : Type} [Fintype I] [DecidableEq I]
    {P : CBlock I} (h : P * P = P) :
    (finrank ℂ (LinearMap.range P.mulVecLin) : ℂ) = P.trace := by
  rw [← (block_projection h).trace, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ I),
    LinearMap.toMatrix_eq_toMatrix',← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']

theorem spinGrade_zero_trace (n : ℕ) [NeZero n] : (spinGrade n).trace = 0 := by
  rw [spinGrade, liftSpin, boxChir, trace_kronecker, trace_kronecker]
  have hz : sigmaZ.trace = 0 := by simp [sigmaZ,Matrix.trace, Fin.sum_univ_two]
  rw [hz,zero_mul,zero_mul]

theorem ordinaryMinus_rank (n : ℕ) [NeZero n] :
    finrank ℂ (LinearMap.range (ordinaryMinus n).mulVecLin) = 6*n^4 := by
  apply Nat.cast_injective (R := ℂ)
  rw [projection_rank_trace (ordinaryMinus_square n),ordinaryMinus,trace_smul,trace_sub,
    trace_one,fullSlot_count,spinGrade_zero_trace,Complex.real_smul]
  push_cast
  ring

variable {n : ℕ} [NeZero n] {D K : CBlock (FullSlot n)}

theorem plusKernel.trace_index (k : plusKernel D K) (h : chargedOverlap D) :
    (finrank ℂ (LinearMap.ker D.mulVecLin) : ℂ) = - (spinGrade n * D).trace := by
  have he := congrArg (Nat.cast (R := ℂ)) (k.nullity h)
  rw [Nat.cast_add, projection_rank_trace h.gw.shifted_square,
    projection_rank_trace (ordinaryMinus_square n),shiftedPlus,shiftedChir,ordinaryMinus,
    mul_sub,mul_one,Algebra.mul_smul_comm,
    trace_smul,trace_add,trace_sub,trace_smul,trace_smul,trace_sub,spinGrade_zero_trace,
    Complex.real_smul,Complex.real_smul,Complex.real_smul] at he
  push_cast at he
  linear_combination -he

theorem plusKernel.sign_trace (k : plusKernel D K) (h : chargedOverlap D)
    {F : SpinTransport (FullSlot n)} (hg : F.grade = spinGrade n)
    (hd : D = F.halfOverlap) :
    (polarSign F.kernel).trace = -2 * (finrank ℂ (LinearMap.ker D.mulVecLin) : ℂ) := by
  rw [k.trace_index h,hd,SpinTransport.halfOverlap,SpinTransport.polarStep,hg,
    Algebra.mul_smul_comm,mul_add,mul_one,← mul_assoc,spinGrade_square,one_mul,
    trace_smul,trace_add,spinGrade_zero_trace,Complex.real_smul]
  push_cast
  ring

end XuGap

#print axioms XuGap.projection_rank_trace
#print axioms XuGap.spinGrade_zero_trace
#print axioms XuGap.ordinaryMinus_rank
#print axioms XuGap.plusKernel.trace_index
#print axioms XuGap.plusKernel.sign_trace
