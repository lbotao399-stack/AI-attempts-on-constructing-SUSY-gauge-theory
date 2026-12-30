import Paper.Step02
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.Ring
noncomputable section
open Matrix Paper
open scoped Kronecker
namespace ActualHeatColorTrace432

/-- The author's actual adjoint derivative in the Pauli chart has zero
individual diagonal entries. -/
theorem actual_ad_diagonal (X : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 3) :
    Paper.ad X a a = 0 := by
  change (1/2:ℂ) * Matrix.trace (pauli a * (X * pauli a - pauli a * X)) = 0
  rw [mul_sub,Matrix.trace_sub, ← Matrix.mul_assoc (pauli a) X (pauli a),
    Matrix.trace_mul_comm (pauli a * X) (pauli a), sub_self, mul_zero]

theorem actual_ad_trace (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix.trace (Paper.ad X) = 0 := by
  unfold Matrix.trace
  simp [actual_ad_diagonal]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Color := Matrix (Fin 3) (Fin 3) ℂ
abbrev Op (ι : Type*) := Matrix (ι × Fin 3) (ι × Fin 3) ℂ

def colorTrace (M : Op ι) (p q : ι) : ℂ := ∑ c : Fin 3, M (p,c) (q,c)

omit [Fintype ι] [DecidableEq ι] in
theorem partial_trace_tensor (A : Matrix ι ι ℂ) (C : Color) (p q : ι) :
  colorTrace (A ⊗ₖ C) p q = A p q * Matrix.trace C := by
  simp [colorTrace,Matrix.trace,Matrix.kroneckerMap,Finset.mul_sum]

omit [DecidableEq ι] in
theorem rooted_single_mark_trace (A B D : Matrix ι ι ℂ) (C : Color)
    (h : Matrix.trace C=0) (p q : ι) :
    colorTrace ((A ⊗ₖ (1:Color)) * (B ⊗ₖ C) * (D ⊗ₖ (1:Color))) p q=0 := by
  rw [←mul_kronecker_mul,one_mul,←mul_kronecker_mul,mul_one,
      partial_trace_tensor,h,mul_zero]

theorem color_free_power (A : Matrix ι ι ℂ) (k : ℕ) :
    (A ⊗ₖ (1:Color))^k = (A^k) ⊗ₖ (1:Color) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,ih,←mul_kronecker_mul,one_mul,pow_succ]

/-- At each spin-site block the finite polynomial's linear coefficient
vanishes for the actual adjoint Lie turn; no large-volume trace cancellation. -/
theorem actual_single_Lie_mark_power (A B : Matrix ι ι ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) (k l : ℕ) (p q : ι) :
    colorTrace ((A ⊗ₖ (1:Color))^k * (B ⊗ₖ Paper.ad X) * (A ⊗ₖ (1:Color))^l) p q=0 := by
  rw [color_free_power,color_free_power]
  exact rooted_single_mark_trace _ _ _ _ (actual_ad_trace X) _ _

/-- Complete linear coefficient of a degree-n power, before taking the
physical sum over spin coordinates. -/
theorem actual_single_Lie_mark_poly (A B : Matrix ι ι ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (p q : ι) :
    colorTrace (∑ k ∈ Finset.range n, (A ⊗ₖ (1:Color))^k * (B ⊗ₖ Paper.ad X) *
      (A ⊗ₖ (1:Color))^(n-1-k)) p q=0 := by
  unfold colorTrace
  simp only [Matrix.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  exact actual_single_Lie_mark_power A B X k (n-1-k) p q

#print axioms actual_ad_diagonal
#print axioms actual_ad_trace
#print axioms partial_trace_tensor
#print axioms rooted_single_mark_trace
#print axioms color_free_power
#print axioms actual_single_Lie_mark_power
#print axioms actual_single_Lie_mark_poly
end ActualHeatColorTrace432
