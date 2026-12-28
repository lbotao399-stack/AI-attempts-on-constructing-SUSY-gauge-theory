import XuGap.ActualMagneticKernelMoment
namespace XuGap.ActualMagneticGraphBound
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualMagneticKernelMoment
variable {I:Type*} [Fintype I] [DecidableEq I]

def rowBound (w:I→I→ℝ) (A:Matrix I I ℂ) (a:ℝ) : Prop :=
  ∀ i,∑ j,w i j*‖A i j‖≤a

def colBound (w:I→I→ℝ) (A:Matrix I I ℂ) (a:ℝ) : Prop :=
  ∀ j,∑ i,w i j*‖A i j‖≤a

omit [DecidableEq I] in
theorem row_add (w:I→I→ℝ) (hw:∀ i j,0≤w i j) (A B:Matrix I I ℂ)
    (a b:ℝ) (ha:rowBound w A a) (hb:rowBound w B b) : rowBound w (A+B) (a+b) := by
  intro i
  calc
    _≤∑ j,w i j*(‖A i j‖+‖B i j‖):=Finset.sum_le_sum
      (fun j _=>mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw i j))
    _≤_:=by simp_rw [mul_add,Finset.sum_add_distrib]; exact add_le_add (ha i) (hb i)

omit [DecidableEq I] in
theorem row_mul (w:I→I→ℝ) (hw:∀ i j,0≤w i j)
    (htri:∀ i j k,w i k≤w i j*w j k) (A B:Matrix I I ℂ)
    (a b:ℝ) (ha0:0≤a) (hb0:0≤b) (ha:rowBound w A a) (hb:rowBound w B b) :
    rowBound w (A*B) (a*b) := by
  intro i
  exact weighted_row_comp w hw htri A B a b ha0 hb0 ha hb i

omit [DecidableEq I] in
theorem row_adjoint (w:I→I→ℝ) (hsym:∀ i j,w i j=w j i) (A:Matrix I I ℂ)
    (a:ℝ) (h:colBound w A a) : rowBound w Aᴴ a := by
  intro i
  simpa [Matrix.conjTranspose_apply,hsym i,Complex.norm_conj] using h i

theorem graph_difference_row (w:I→I→ℝ) (hw:∀ i j,0≤w i j)
    (htri:∀ i j k,w i k≤w i j*w j k) (hsym:∀ i j,w i j=w j i)
    (H C N F:Matrix I I ℂ) (a b d:ℝ) (ha0:0≤a) (hb0:0≤b) (hd0:0≤d)
    (hH:rowBound w H a) (hHC:colBound w H a) (hC:rowBound w C b) (hCC:colBound w C b)
    (hN:rowBound w (N-1) d)
    (heq:F-H=C+Cᴴ+C*Cᴴ+(H+C)*(N-1)*(H+C)ᴴ) :
    rowBound w (F-H) (b+b+b*b+(a+b)*d*(a+b)) := by
  have hCt := row_adjoint w hsym C b hCC
  have hB := row_add w hw H C a b hH hC
  have hBt : rowBound w (H+C)ᴴ (a+b) := by
    rw [Matrix.conjTranspose_add]
    exact row_add w hw Hᴴ Cᴴ a b (row_adjoint w hsym H a hHC) hCt
  rw [heq]
  exact row_add w hw _ _ _ _
    (row_add w hw _ _ _ _ (row_add w hw C Cᴴ b b hC hCt)
      (row_mul w hw htri C Cᴴ b b hb0 hb0 hC hCt))
    (row_mul w hw htri _ _ _ _ (by positivity) (by positivity)
      (row_mul w hw htri _ _ _ _ (by positivity) hd0 hB hN) hBt)

omit [DecidableEq I] in
theorem hermitian_col (w:I→I→ℝ) (hsym:∀ i j,w i j=w j i)
    (A:Matrix I I ℂ) (ha:Aᴴ=A) (a:ℝ) (h:rowBound w A a) :
    colBound w A a := by
  intro j
  have he (i:I) : ‖A i j‖=‖A j i‖ := by
    have hh := congrArg (fun B:Matrix I I ℂ=> B i j) ha
    simpa [Matrix.conjTranspose_apply,Complex.norm_conj] using (congrArg norm hh).symm
  simpa only [hsym j,he] using h j

#print axioms hermitian_col
#print axioms row_add
#print axioms row_mul
#print axioms row_adjoint
#print axioms graph_difference_row
end
end XuGap.ActualMagneticGraphBound
