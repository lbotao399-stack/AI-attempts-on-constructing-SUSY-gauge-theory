import Step05ActualNativeRectangularWeightedAdd432
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Exact finite real matrix upper quadratic bound from both absolute
row and column sums, no extra volume factor. Used only with actual
native Htree weighted matrix later. -/
namespace Step17Source.Occupied.HardTwo
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {K:Type}[Fintype K]

theorem actualFirstSymmetricSchurQuadUpper432(A:Matrix K K ℝ)(C:ℝ)
    (hrow:∀i,∑j:K,|A i j|≤C)(hcol:∀j,∑i:K,|A i j|≤C)(x:K→ℝ):
    x⬝ᵥ(A*ᵥx)≤C*∑i,x i^2:=by
  classical
  have hterm(i j:K):x i*(A i j*x j)≤|A i j| *((x i)^2+(x j)^2)/2:=by
    have h0:x i*(A i j*x j)≤|x i*(A i j*x j)|:=le_abs_self _
    rw [abs_mul,abs_mul] at h0
    have h1:|x i| *|x j|≤((x i)^2+(x j)^2)/2:=by
      have h:=sq_nonneg (|x i| - |x j|)
      rw [sub_sq,sq_abs,sq_abs] at h
      linarith
    calc
      _≤|x i| *(|A i j| *|x j|):=h0
      _=|A i j| *(|x i| *|x j|):=by ring
      _≤|A i j| *(((x i)^2+(x j)^2)/2):=mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _=_:=by ring
  have hr:(∑i:K,∑j:K,|A i j| *(x i)^2)≤C*∑i:K,x i^2:=by
    simp_rw [←Finset.sum_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _))
  have hc:(∑i:K,∑j:K,|A i j| *(x j)^2)≤C*∑j:K,x j^2:=by
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _))
  calc
    _=∑i:K,∑j:K,x i*(A i j*x j):=by
      change (∑i:K,x i*(∑j:K,A i j*x j))=_
      simp_rw [Finset.mul_sum]
    _≤∑i:K,∑j:K,|A i j| *((x i)^2+(x j)^2)/2:=Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>hterm i j))
    _=((∑i:K,∑j:K,|A i j| *(x i)^2)+(∑i:K,∑j:K,|A i j| *(x j)^2))/2:=by
      simp_rw [mul_add,add_div,Finset.sum_add_distrib,←Finset.sum_div]
    _≤_:=by linarith
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSymmetricSchurQuadUpper432
