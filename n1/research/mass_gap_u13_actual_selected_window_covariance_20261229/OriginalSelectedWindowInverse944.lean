import XuGap.OriginalSelectedWindowAssembly944
import XuGap.ActualStationaryPrimaryInverse948

/-! Original selected principal inverses of Lemma 10.6 preserve
the common weighted moment budgets of the identity-completed
matrix. The positive gap on each literal principal compression
is supplied by original all-crossing-row coercivity. No new
per-root inverse assumptions after gap. -/
noncomputable section
namespace XuGap
open Matrix
open scoped Matrix BigOperators
open ActualStationaryPrimaryInverse948 NativeStationaryHessianInverseDecay947
variable {I:Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem originalSelectedMomentRestrict944 (A:Matrix I I ℂ) (O:Finset I) (d:I→I→ℝ)
    (a M:ℝ) (hd:∀ i j,0≤d i j)
    (hr:∀ i,∑ j,d i j*Real.exp (a*d i j)*‖A i j‖≤M)
    (hc:∀ j,∑ i,d i j*Real.exp (a*d i j)*‖A i j‖≤M) :
    (∀ i:O,∑ j:O,d i.val j.val*Real.exp (a*d i.val j.val)*‖A i.val j.val‖≤M) ∧
    (∀ j:O,∑ i:O,d i.val j.val*Real.exp (a*d i.val j.val)*‖A i.val j.val‖≤M) := by
  constructor
  · intro i
    rw [←Finset.sum_subtype O (fun _=>Iff.rfl) (fun j=>d i.val j*Real.exp (a*d i.val j)*‖A i.val j‖)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _=>by
      exact mul_nonneg (mul_nonneg (hd i.val j) (Real.exp_nonneg _)) (norm_nonneg _))).trans (hr i.val)
  · intro j
    rw [←Finset.sum_subtype O (fun _=>Iff.rfl) (fun i=>d i j.val*Real.exp (a*d i j.val)*‖A i j.val‖)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>by
      exact mul_nonneg (mul_nonneg (hd i j.val) (Real.exp_nonneg _)) (norm_nonneg _))).trans (hc j.val)

theorem originalSelectedInverseEntries944 (A:Matrix I I ℂ) (O:I→Finset I) (hj:∀ j,j∈O j)
    (d:I→I→ℝ) (a M γ c:ℝ)
    (hγ:0<γ) (hc:0<c) (hca:c≤a) (hM:0≤M) (hcM:c*M≤γ/2)
    (hd:∀ i j,0≤d i j) (hDiag:∀ i,d i i=0) (hs:∀ i j,d i j=d j i)
    (ht:∀ o i j,|d o i-d o j|≤d i j)
    (hr:∀ i,∑ j,d i j*Real.exp (a*d i j)*‖A i j‖≤M)
    (hcol:∀ j,∑ i,d i j*Real.exp (a*d i j)*‖A i j‖≤M)
    (hGap:∀ (j:I) (v:EuclideanSpace ℂ (O j)),γ*‖v‖≤
      ‖Matrix.toEuclideanLin (A.submatrix (fun k:O j=>k.val) (fun k:O j=>k.val)) v‖) :
    (∀ j, IsUnit ((A.submatrix (fun k:O j=>k.val) (fun k:O j=>k.val))).det) ∧
    (∀ j (i:O j),‖originalSelectedLiteralColumn944 A O hj j i‖≤
      (2/γ)*Real.exp (-c*d i.val j)) := by
  have hInverse(j:I):let B:=A.submatrix (fun k:O j=>k.val) (fun k:O j=>k.val)
      B*B⁻¹=1 := (inverse_exists _ _ hγ (hGap j)).1
  constructor
  · intro j
    have hh:=congrArg Matrix.det (hInverse j)
    rw [Matrix.det_mul,Matrix.det_one] at hh
    exact isUnit_of_mul_eq_one _ _ hh
  · intro j i
    let B:=A.submatrix (fun k:O j=>k.val) (fun k:O j=>k.val)
    let d':O j→O j→ℝ :=fun k l=>d k.val l.val
    have ⟨hrow',hcol'⟩:=originalSelectedMomentRestrict944 A (O j) d a M hd hr hcol
    exact hessian_inverse_entry_decay d' a M γ c B B⁻¹ (hInverse j)
      hγ hc hca hM hcM (fun i j=>hd i.val j.val) (fun i=>hDiag i.val)
      (fun i j=>hs i.val j.val) (fun o i j=>ht o.val i.val j.val) hrow' hcol'
      (hGap j) i ⟨j,hj j⟩

#print axioms originalSelectedMomentRestrict944
#print axioms originalSelectedInverseEntries944
end XuGap
