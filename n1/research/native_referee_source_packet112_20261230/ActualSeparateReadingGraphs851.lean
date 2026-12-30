import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

noncomputable section
open Matrix
open scoped BigOperators

namespace ActualSeparateReadingGraphs851

variable {v k:Type} [Fintype v] [Fintype k]

theorem readingGraphDifference
    (A:Matrix v v ℂ)(B:Matrix v k ℂ)(C:Matrix k v ℂ)(D:Matrix k k ℂ)
    (X Y R S:Matrix k v ℂ)(M N:Matrix v v ℂ)
    (hM:M=A+B*X)(hN:N=A+B*Y)
    (hR:R*M=C+D*X)(hS:S*N=C+D*Y):
    (R-S)*N=(D-R*B)*(X-Y):=by
  have hm : M-N=B*(X-Y):=by
    rw [hM,hN,Matrix.mul_sub]
    abel
  have hr:R*N=R*M-R*(M-N):=by
    rw [Matrix.mul_sub]
    abel
  rw [Matrix.sub_mul,hr,hR,hS,hm,←Matrix.mul_assoc,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub]
  abel

#print axioms readingGraphDifference
end ActualSeparateReadingGraphs851
