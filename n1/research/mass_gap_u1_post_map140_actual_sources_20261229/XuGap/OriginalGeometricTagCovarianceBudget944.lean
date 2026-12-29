import XuGap.OriginalGeometricTagCovariance944
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.BigOperators

/-! One-tag absolute coefficient budget: a whole ideal tag-independent
coefficient cancels in its tag differences, not rootwise. No factor
of period volume squared. Actual complete one-tag tensor bounds and
spare reanchoring remain the source of EF and EG. -/
namespace XuGap
open scoped BigOperators
noncomputable section
variable {n:ℕ} {A:Type*} [Fintype A]

theorem originalGeomPairWeightMass944 (w:Fin n→A→ℝ) (hw:∀ i,∑ a,w i a=1):
    ∑ p:OriginalGeomPair944 n A,originalGeomPairWeight944 w p=1:=by
  classical
  unfold originalGeomPairWeight944
  rw [Fintype.sum_prod_type]
  simp_rw [←Finset.mul_sum,originalGeomWeightMass944 w hw,mul_one]
  exact originalGeomWeightMass944 w hw

omit [Fintype A] in
theorem originalGeomPairWeightNonneg944 (w:Fin n→A→ℝ) (hw:∀ i a,0≤w i a) (p:OriginalGeomPair944 n A):
    0≤originalGeomPairWeight944 w p:=by
  unfold originalGeomPairWeight944 originalGeomWeight944
  exact mul_nonneg (Finset.prod_nonneg fun i _=>hw i _) (Finset.prod_nonneg fun i _=>hw i _)

omit [Fintype A] in
theorem originalGeomWeightComplex944 (w:Fin n→A→ℝ) (θ:Fin n→A):
    originalGeomWeight944 (fun i a=>(w i a:ℂ)) θ=((originalGeomWeight944 w θ:ℝ):ℂ):=by
  unfold originalGeomWeight944; simp [Complex.ofReal_prod]

omit [Fintype A] in
theorem originalGeomPairWeightComplex944 (w:Fin n→A→ℝ) (p:OriginalGeomPair944 n A):
    originalGeomPairWeight944 (fun i a=>(w i a:ℂ)) p=((originalGeomPairWeight944 w p:ℝ):ℂ):=by
  unfold originalGeomPairWeight944
  rw [originalGeomWeightComplex944,originalGeomWeightComplex944]; norm_cast

theorem originalGeomCovarianceBudget944 (w:Fin n→A→ℝ) (hw:∀ i,∑ a,w i a=1) (hp:∀ i a,0≤w i a)
    (F G:(Fin n→A)→ℂ) (EF EG:Fin n→ℝ) (hEF:∀ v,0≤EF v) (_hEG:∀ v,0≤EG v)
    (hF:∀ (v:Fin n) (p:OriginalGeomPair944 n A), ‖F p.1-F (originalGeomSwap944 v p).1‖≤EF v)
    (hG:∀ (v:Fin n) (p:OriginalGeomPair944 n A), ‖G (originalGeomHybrid944 v.val p)-G (originalGeomHybrid944 (v.val+1) p)‖≤EG v):
    2*‖(∑ θ:Fin n→A,((originalGeomWeight944 w θ:ℝ):ℂ)*F θ*G θ)-
      (∑ θ:Fin n→A,((originalGeomWeight944 w θ:ℝ):ℂ)*F θ)*
      (∑ θ:Fin n→A,((originalGeomWeight944 w θ:ℝ):ℂ)*G θ)‖≤∑ v,EF v*EG v:=by
  classical
  have hcw:∀ i,∑ a,(w i a:ℂ)=1:=by intro i; exact_mod_cast hw i
  have h:=originalGeomCovariance944 (fun i a=>(w i a:ℂ)) hcw F G
  simp_rw [originalGeomWeightComplex944,originalGeomPairWeightComplex944] at h
  have hh:=congrArg norm h
  simp only [norm_mul] at hh
  have hTwo:‖(2:ℂ)‖=(2:ℝ):=by norm_num
  rw [hTwo] at hh
  rw [hh]
  calc
    _≤∑ v:Fin n,‖∑ p:OriginalGeomPair944 n A,((originalGeomPairWeight944 w p:ℝ):ℂ)*
      (F p.1-F (originalGeomSwap944 v p).1)*
      (G (originalGeomHybrid944 v.val p)-G (originalGeomHybrid944 (v.val+1) p))‖:=norm_sum_le _ _
    _≤∑ v:Fin n,∑ p:OriginalGeomPair944 n A,originalGeomPairWeight944 w p*(EF v*EG v):=by
      apply Finset.sum_le_sum; intro v hv
      apply le_trans (norm_sum_le _ _)
      apply Finset.sum_le_sum; intro p hmem
      have hpp:=originalGeomPairWeightNonneg944 w hp p
      simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hpp]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hF v p) (hG v p) (norm_nonneg _) (hEF v)) hpp
    _=∑ v,EF v*EG v:=by
      simp_rw [←Finset.sum_mul,originalGeomPairWeightMass944 w hw,one_mul]

#print axioms originalGeomPairWeightMass944
#print axioms originalGeomPairWeightNonneg944
#print axioms originalGeomWeightComplex944
#print axioms originalGeomPairWeightComplex944
#print axioms originalGeomCovarianceBudget944
end
end XuGap
