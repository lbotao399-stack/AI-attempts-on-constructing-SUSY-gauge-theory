import XuGap.OriginalShortRectGram851
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Positivity
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators Matrix
open Matrix
variable {X I J K:Type} [PseudoMetricSpace X] [Fintype I] [Fintype J] [Fintype K]
 (xi:I→X)(xj:J→X)(xk:K→X)(ρ:ℝ)
/-- One actual common lifted distance weight for both rectangular rows
and columns. No output dimension or volume factor in multiplication. -/
def originalShortWeightedRows851 (A:Matrix I J ℂ)(b:ℝ):Prop:=
  (∀ i,∑ j,‖A i j‖*Real.exp (ρ*dist (xi i) (xj j))≤b) ∧
  (∀ j,∑ i,‖A i j‖*Real.exp (ρ*dist (xi i) (xj j))≤b)
variable (hρ:0≤ρ)
include hρ in
omit [Fintype I] [Fintype J] [Fintype K] in
theorem originalShortWeightTriangle851 (i:I)(j:J)(k:K):
    Real.exp (ρ*dist (xi i) (xk k))≤
      Real.exp (ρ*dist (xi i) (xj j))*Real.exp (ρ*dist (xj j) (xk k)):=by
  rw [←Real.exp_add,←mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hρ)
theorem originalShortWeightedAdj851 (A:Matrix I J ℂ)(b:ℝ)
    (h:originalShortWeightedRows851 xi xj ρ A b):originalShortWeightedRows851 xj xi ρ Aᴴ b:=by
  constructor
  · intro j
    simpa [Matrix.conjTranspose_apply,Complex.norm_conj,dist_comm (xj j)] using h.2 j
  · intro i
    simpa [Matrix.conjTranspose_apply,Complex.norm_conj,dist_comm (xj _)] using h.1 i
include hρ in
omit [Fintype I] in
theorem originalShortWeightedRowMul851 (A:Matrix I J ℂ)(B:Matrix J K ℂ)(a b:ℝ)
    (ha:∀ i,∑ j,‖A i j‖*Real.exp (ρ*dist (xi i) (xj j))≤a)
    (hb:∀ j,∑ k,‖B j k‖*Real.exp (ρ*dist (xj j) (xk k))≤b)
    (hb0:0≤b)(i:I):∑ k,‖(A*B) i k‖*Real.exp (ρ*dist (xi i) (xk k))≤a*b:=by
  calc
    _≤∑ k,∑ j,(‖A i j‖*Real.exp (ρ*dist (xi i) (xj j)))*(‖B j k‖*Real.exp (ρ*dist (xj j) (xk k))):=by
      apply Finset.sum_le_sum
      intro k hk
      rw [Matrix.mul_apply]
      apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le).trans
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul,show (‖A i j‖*Real.exp (ρ*dist (xi i) (xj j)))*(‖B j k‖*Real.exp (ρ*dist (xj j) (xk k)))=
        (‖A i j‖*‖B j k‖)*(Real.exp (ρ*dist (xi i) (xj j))*Real.exp (ρ*dist (xj j) (xk k))) by ring]
      exact mul_le_mul_of_nonneg_left (originalShortWeightTriangle851 xi xj xk ρ hρ i j k) (by positivity)
    _= ∑ j,(‖A i j‖*Real.exp (ρ*dist (xi i) (xj j)))*∑ k,‖B j k‖*Real.exp (ρ*dist (xj j) (xk k)):=by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _≤ ∑ j,(‖A i j‖*Real.exp (ρ*dist (xi i) (xj j)))*b:=by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hb j) (by positivity)
    _≤_:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right (ha i) hb0
include hρ in
/-- The same actual exponential row-and-column envelope is multiplicative
for rectangular products; no dimension-dependent operator norm loss. -/
theorem originalShortWeightedMul851 (A:Matrix I J ℂ)(B:Matrix J K ℂ)(a b:ℝ)
    (ha:originalShortWeightedRows851 xi xj ρ A a)
    (hb:originalShortWeightedRows851 xj xk ρ B b)(ha0:0≤a)(hb0:0≤b):
    originalShortWeightedRows851 xi xk ρ (A*B) (a*b):=by
  constructor
  · exact originalShortWeightedRowMul851 xi xj xk ρ hρ A B a b ha.1 hb.1 hb0
  · have hA:=originalShortWeightedAdj851 xi xj ρ A a ha
    have hB:=originalShortWeightedAdj851 xj xk ρ B b hb
    have h:=originalShortWeightedRowMul851 xk xj xi ρ hρ Bᴴ Aᴴ b a hB.1 hA.1 ha0
    intro k
    rw [←Matrix.conjTranspose_mul] at h
    simpa [Matrix.conjTranspose_apply,Complex.norm_conj,dist_comm (xk k),mul_comm b a] using h k
/-- Additive row budget for exact changed terms. -/
theorem originalShortWeightedAdd851 (A B:Matrix I J ℂ)(a b:ℝ)
    (ha:originalShortWeightedRows851 xi xj ρ A a)(hb:originalShortWeightedRows851 xi xj ρ B b):
    originalShortWeightedRows851 xi xj ρ (A+B) (a+b):=by
  constructor
  · intro i
    calc
      _≤∑ j,(‖A i j‖+‖B i j‖)*Real.exp (ρ*dist (xi i) (xj j)):=Finset.sum_le_sum
        (fun j hj=>mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_pos _).le)
      _≤_:=by simp only [add_mul,Finset.sum_add_distrib];exact add_le_add (ha.1 i) (hb.1 i)
  · intro j
    calc
      _≤∑ i,(‖A i j‖+‖B i j‖)*Real.exp (ρ*dist (xi i) (xj j)):=Finset.sum_le_sum
        (fun i hi=>mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_pos _).le)
      _≤_:=by simp only [add_mul,Finset.sum_add_distrib];exact add_le_add (ha.2 j) (hb.2 j)
#print axioms originalShortWeightedAdj851
#print axioms originalShortWeightedMul851
#print axioms originalShortWeightedAdd851
end
end XuGap.NativeSchwartz
