import XuGap.ActualU1AdjointAlgebraU01
/-! Exact two group-only inverse color declarations extracted from original
ActualOldNativeOriginalOutputFlatMatrix432. Noncoimportable with unsplit source. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
noncomputable section
theorem actualOldAdjColorInverseCompose432(g:SU2)(c k:Fin 3):
    ∑d:Fin 3,adjColor g c d*adjColor g⁻¹ d k=(if c=k then 1 else 0):=by
  have h:=adjoint_mul g g⁻¹
  rw [mul_inv_cancel,adjoint_one] at h
  have hh:=congrArg (fun M:Mat3=>Complex.re (M c k)) h.symm
  by_cases hck:c=k <;> simpa [adMatrix,Matrix.mul_apply,Matrix.one_apply,Complex.ofReal_mul,Complex.re_sum,hck] using hh

theorem actualOldAdjColorInverseVector432(g:SU2)(z:Fin 3→ℝ)(c:Fin 3):
    ∑d:Fin 3,adjColor g c d*(∑k:Fin 3,adjColor g⁻¹ d k*z k)=z c:=by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _=∑k:Fin 3,(∑d:Fin 3,adjColor g c d*adjColor g⁻¹ d k)*z k:=by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    _=_:=by simp [actualOldAdjColorInverseCompose432,mul_ite]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldAdjColorInverseVector432
