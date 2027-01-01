import XuGap.ActualU1AdjointAlgebraU01
import Mathlib.Tactic

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix

/-- Exact real physical adjoint color column orthogonality
from the actual native adMatrix unitary, not from an
independently chosen rotation. -/
theorem rawTopAdjointColorOrthogonal432(g:SU2)(b c:Fin 3):
    (∑a:Fin 3,adjColor g a b*adjColor g a c)=if b=c then 1 else 0:=by
  have h:=congrArg (fun M:Mat3=>M b c) (adjoint_unitaryL g)
  apply Complex.ofReal_injective
  push_cast
  by_cases he:b=c <;> simpa [adMatrix,Matrix.mul_apply,Matrix.one_apply,he] using h

/-- Actual color norm square on the literal row is preserved
by the same physical root change, all three colors once. -/
theorem rawTopAdjointColorSquare432(g:SU2)(k:Fin 3→ℝ):
    (∑a:Fin 3,(∑b:Fin 3,adjColor g a b*k b)^2)=∑b:Fin 3,(k b)^2:=by
  classical
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  calc
    _=∑b:Fin 3,∑c:Fin 3,∑a:Fin 3,
      (adjColor g a b*k b)*(adjColor g a c*k c):=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.sum_comm]
    _=∑b:Fin 3,∑c:Fin 3,(k b*k c)*
      (∑a:Fin 3,adjColor g a b*adjColor g a c):=by
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro c hc
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _=∑b:Fin 3,k b*k b:=by
      simp [rawTopAdjointColorOrthogonal432,Finset.mul_sum]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopAdjointColorOrthogonal432
#print axioms Step17Source.Occupied.Marked.rawTopAdjointColorSquare432
