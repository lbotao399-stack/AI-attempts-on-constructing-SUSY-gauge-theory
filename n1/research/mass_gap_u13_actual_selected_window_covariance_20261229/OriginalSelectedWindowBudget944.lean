import XuGap.OriginalSelectedWindowDefect944

/-! Original Lemma 10.6 selected-window defect: the actual off-window
mask carries the genuine radius gain. Both row and column norms are
paid from the same selected columns, retaining every crossing row. -/
noncomputable section
namespace XuGap
open Matrix
open scoped Matrix BigOperators
open ActualStationaryHessianRows948
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem selectedWindowDefectBudget944 (O:I→Finset I) (A:Matrix I I ℂ)
    (r:∀ j:I,O j→ℂ) (hj:∀ j,j∈O j)
    (hSolve:∀ j,(A.submatrix (fun k:O j=>k.val) (fun k:O j=>k.val))*ᵥ r j=
      Pi.single ⟨j,hj j⟩ 1)
    (d:I→I→ℝ) (ht:∀ i j k,d i k≤d i j+d j k)
    (hs:∀ i j,d i j=d j i)
    (a R C D:ℝ) (ha:0≤a) (hC:0≤C) (hD:0≤D)
    (hMargin:∀ i j,i∉O j→R≤d i j)
    (haR:row (expWeight d (2*a) id id) A C)
    (haC:col (expWeight d (2*a) id id) A C)
    (hrR:row (expWeight d (2*a) id id) (selectedWindowColumn944 O r) D)
    (hrC:col (expWeight d (2*a) id id) (selectedWindowColumn944 O r) D) :
    let E:=A*selectedWindowColumn944 O r-1
    row (expWeight d a id id) E (Real.exp (-a*R)*(C*D)) ∧
    col (expWeight d a id id) E (Real.exp (-a*R)*(C*D)) := by
  intro E
  have hpR:= row_product d (2*a) (by positivity) ht id id id _ _ C D hC hD haR hrR
  have hpC:= col_product d (2*a) (by positivity) ht hs id id id _ _ C D hC hD haC hrC
  have hterm(i j:I) : expWeight d a id id i j * ‖E i j‖ ≤
      Real.exp (-a*R) * (expWeight d (2*a) id id i j * ‖(A*selectedWindowColumn944 O r) i j‖) := by
    have he:=selectedWindowDefectExact944 O A r hj hSolve
    change E=_ at he
    rw [he]
    by_cases hi:i∈O j
    · simp [hi,expWeight]; positivity
    · simp only [if_neg hi,expWeight,id_eq]
      rw [←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [←Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (hMargin i j hi) ha])
  constructor
  · intro i
    calc
      _≤∑ j,Real.exp (-a*R)*(expWeight d (2*a) id id i j*‖(A*selectedWindowColumn944 O r) i j‖) :=
        Finset.sum_le_sum (fun j _=>hterm i j)
      _≤_:=by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hpR i) (Real.exp_nonneg _)
  · intro j
    calc
      _≤∑ i,Real.exp (-a*R)*(expWeight d (2*a) id id i j*‖(A*selectedWindowColumn944 O r) i j‖) :=
        Finset.sum_le_sum (fun i _=>hterm i j)
      _≤_:=by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hpC j) (Real.exp_nonneg _)

#print axioms selectedWindowDefectBudget944
end XuGap
