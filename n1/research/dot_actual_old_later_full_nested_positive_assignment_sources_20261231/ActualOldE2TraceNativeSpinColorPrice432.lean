import ActualOldE2TraceGroupedRootedNormalized432
import XuGap.ActualU1AdjointAlgebraU01

/-! Actual gammaSpin and actual real adjColor entry caps, not
independent numerical assumptions. Direct application of
the original physical E2 rooted trace normalization. Source
only, native replay remains separate. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
  XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section

theorem actualOldGammaSpinEntryBound432(ν i j:Fin 4):
    ‖gammaSpin ν i j‖≤1:=by
  fin_cases ν <;> fin_cases i <;> fin_cases j <;>
    norm_num [gammaSpin,Complex.norm_I]

/-- The actual compiled adjoint unitary donor at this literal
real coefficient. Column sum of real squares equals one,
so every true entry has absolute value at most one. -/
theorem actualOldAdjColorEntryBound432(u:SU2)(a b:Fin 3):
    ‖(adjColor u a b:ℂ)‖≤1:=by
  have h:=congrArg (fun A:Mat3=>(A b b).re) (adjoint_unitaryL u)
  simp [adMatrix,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_three,
    Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im] at h
  rw [Complex.norm_real,Real.norm_eq_abs]
  fin_cases a <;> nlinarith [sq_nonneg (adjColor u 0 b),
    sq_nonneg (adjColor u 1 b),sq_nonneg (adjColor u 2 b),
    sq_abs (adjColor u 0 b),sq_abs (adjColor u 1 b),sq_abs (adjColor u 2 b)]

variable {n:ℕ}[NeZero n]{k:ℕ}

/-- Actual fixed degree cutoff E2 singleton trace row,
weighted by current physical h exactly once. The one
chosen physical (ν,a,b) uses the same forward/backward root
budget. Summing all 4*3*2 such outer fixed choices is finite;
the closed diagonal sum is already fully included here. -/
theorem actualOldE2TraceGroupedPhysicalFiniteMass432
    (hk:0<k)(β h t:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)
    (U:Config n)(x:Site n)(α:Fin 2)(ν:Fin 4)(a:Fin 3)(b:Fin 2)(J:ℕ):
    (∑j∈Finset.range (J+1),∑r:Fin k,
      ∑v:Site n,∑mid:Fin (j+1)→Site n,∑i:OldFermionFiber,
      h*‖actualOldEquationPathCoeff β h t U x α
        (.e2Trace ν a b (v,i) (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩))‖)≤
      (1/(β*t))*(4*12*(k:ℝ)*
        (∑j∈Finset.range (J+1),actualOldRootedRotorDegreeBudget432 k j)):=by
  classical
  calc
    _≤∑j∈Finset.range (J+1),∑r:Fin k,
      ∑v:Site n,∑mid:Fin (j+1)→Site n,∑i:OldFermionFiber,
      (1/(β*t))*‖actualOldTrueGroupedDPathSiteStrike U x ν a v v
        (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩) i i‖:=
      Finset.sum_le_sum fun j _=>Finset.sum_le_sum fun r _=>
      Finset.sum_le_sum fun v _=>Finset.sum_le_sum fun mid _=>
      Finset.sum_le_sum fun i _=>actualOldE2TraceRawWeightedPoint432 β h t hβ hh ht
        U x α ν a b (v,i) ⟨(j,r),mid⟩ (actualOldGammaSpinEntryBound432 ν _ _)
    _≤_:=by
      simp_rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (actualOldGroupedSymmetricTraceFinite432 hk U x ν a J
          (fun b=>actualOldAdjColorEntryBound432 (U (retreat x ν,ν))⁻¹ a b)) (by positivity)

end
end XuGap.ActualMicroscopicRowsU01
