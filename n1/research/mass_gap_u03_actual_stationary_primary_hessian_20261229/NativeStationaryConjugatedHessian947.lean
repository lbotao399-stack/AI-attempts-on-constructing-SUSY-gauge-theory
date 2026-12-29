import XuGap.ActualNativeSignSchur
import Mathlib
namespace XuGap.NativeStationaryConjugatedHessian947
noncomputable section
open scoped Matrix BigOperators
open Real Set
open XuGap.ActualNativeSignSchur
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem exp_chord_le (t:ℝ):|Real.exp t-1|≤|t| * Real.exp |t|:=by
  have hconv:Convex ℝ (Icc (-|t|) |t|):=convex_Icc _ _
  have hd:∀ x∈Icc (-|t|) |t|,DifferentiableAt ℝ Real.exp x:=fun x _=>Real.differentiable_exp x
  have hb:∀ x∈Icc (-|t|) |t|,‖deriv Real.exp x‖≤Real.exp |t|:=by
    intro x hx
    rw [Real.deriv_exp,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr hx.2
  have h0:(0:ℝ)∈Icc (-|t|) |t|:=⟨by linarith [abs_nonneg t],abs_nonneg t⟩
  have ht:t∈Icc (-|t|) |t|:=⟨neg_abs_le t,le_abs_self t⟩
  have h:=hconv.norm_image_sub_le_of_norm_deriv_le hd hb h0 ht
  simpa [Real.norm_eq_abs,Real.exp_zero,mul_comm] using h

def originWeight (d:I→I→ℝ) (c:ℝ) (o:I):Matrix I I ℂ:=
  Matrix.diagonal (fun i=>(Real.exp (c*d o i):ℂ))

def conjugated (d:I→I→ℝ) (c:ℝ) (o:I) (A:Matrix I I ℂ):Matrix I I ℂ:=
  originWeight d c o*A*originWeight d (-c) o

theorem originWeight_inverse (d:I→I→ℝ) (c:ℝ) (o:I):
    originWeight d c o*originWeight d (-c) o=1:=by
  unfold originWeight
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h:i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
    rw [←Complex.ofReal_mul,←Real.exp_add,show c*d o i+ -c*d o i=0 by ring,Real.exp_zero]
    norm_num
  · simp [Matrix.diagonal, h,Matrix.one_apply_ne h]

theorem conjugated_entry (d:I→I→ℝ) (c:ℝ) (o:I) (A:Matrix I I ℂ) (i j:I):
    conjugated d c o A i j=(Real.exp (c*(d o i-d o j)):ℂ)*A i j:=by
  unfold conjugated originWeight
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  calc
    _= (Real.exp (c*d o i):ℂ)*(Real.exp (-c*d o j):ℂ)*A i j:=by ring
    _=_:=by rw [←Complex.ofReal_mul,←Real.exp_add];congr 2;ring

/-- Actual exponential conjugation error. The slice Hessian
coefficient domain remains the same finite raw Euclidean matrix.
Both weighted row/column first moments are needed only for Schur. -/
theorem conjugated_error_entry (d:I→I→ℝ) (c a:ℝ) (o:I) (A:Matrix I I ℂ)
    (hc:0≤c) (hca:c≤a) (hd:∀ i j,0≤d i j)
    (htri:∀ i j,|d o i-d o j|≤d i j) (i j:I):
    ‖(conjugated d c o A-A) i j‖≤c*(d i j*Real.exp (a*d i j)*‖A i j‖):=by
  rw [Matrix.sub_apply,conjugated_entry,←sub_one_mul,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real]
  rw [Real.norm_eq_abs]
  have ht:|c*(d o i-d o j)|≤c*d i j:=by rw [abs_mul,abs_of_nonneg hc];exact mul_le_mul_of_nonneg_left (htri i j) hc
  have he:Real.exp |c*(d o i-d o j)|≤Real.exp (a*d i j):=
    Real.exp_le_exp.mpr (ht.trans (mul_le_mul_of_nonneg_right hca (hd i j)))
  have hb:|Real.exp (c*(d o i-d o j))-1|≤c*d i j*Real.exp (a*d i j):=
    (exp_chord_le _).trans (mul_le_mul ht he (Real.exp_nonneg _) (mul_nonneg hc (hd i j)))
  exact (mul_le_mul_of_nonneg_right hb (norm_nonneg (A i j))).trans_eq (by ring)

theorem conjugated_error_energy (d:I→I→ℝ) (c a M:ℝ) (o:I) (A:Matrix I I ℂ)
    (hc:0≤c) (hca:c≤a) (hM:0≤M) (hd:∀ i j,0≤d i j)
    (htri:∀ i j,|d o i-d o j|≤d i j)
    (hr:∀ i,∑ j,d i j*Real.exp (a*d i j)*‖A i j‖≤M)
    (hcol:∀ j,∑ i,d i j*Real.exp (a*d i j)*‖A i j‖≤M) (v:I→ℂ):
    ∑ i,‖(conjugated d c o A-A).mulVec v i‖^2≤(c*M)^2*∑ i,‖v i‖^2:=by
  apply matrix_schur_energy _ v (c*M) (mul_nonneg hc hM)
  · intro i
    calc
      _≤∑ j,c*(d i j*Real.exp (a*d i j)*‖A i j‖):=
        Finset.sum_le_sum fun j _=>conjugated_error_entry d c a o A hc hca hd htri i j
      _≤_:=by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hr i) hc
  · intro j
    calc
      _≤∑ i,c*(d i j*Real.exp (a*d i j)*‖A i j‖):=
        Finset.sum_le_sum fun i _=>conjugated_error_entry d c a o A hc hca hd htri i j
      _≤_:=by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hcol j) hc

end
end XuGap.NativeStationaryConjugatedHessian947
#print axioms XuGap.NativeStationaryConjugatedHessian947.exp_chord_le
#print axioms XuGap.NativeStationaryConjugatedHessian947.originWeight_inverse
#print axioms XuGap.NativeStationaryConjugatedHessian947.conjugated_entry
#print axioms XuGap.NativeStationaryConjugatedHessian947.conjugated_error_entry
#print axioms XuGap.NativeStationaryConjugatedHessian947.conjugated_error_energy
