import XuGap.OriginalSelectedCovariancePositive944

/-! Same selected window defect E and full reference inverse B:
both original absolute row and column budgets imply actual C's
positive covariance floor without a new independently selected C. -/
namespace XuGap
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem originalRealRowsMul944 (X Y:Matrix ι ι ℝ) (A B:ℝ) (hB:0≤B)
    (hx:∀ i,∑ j,|X i j|≤A) (hy:∀ i,∑ j,|Y i j|≤B) :
    ∀ i,∑ j,|(X*Y) i j|≤A*B := by
  intro i
  calc
    _≤∑ j,∑ k,|X i k| * |Y k j|:=Finset.sum_le_sum (fun j _=>by
      rw [Matrix.mul_apply,←Finset.sum_congr rfl (fun k _=>abs_mul (X i k) (Y k j))]
      exact Finset.abs_sum_le_sum_abs _ _)
    _=∑ k,|X i k| * (∑ j,|Y k j|):=by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _≤∑ k,|X i k| * B:=Finset.sum_le_sum fun k _=>mul_le_mul_of_nonneg_left (hy k) (abs_nonneg _)
    _≤_:=by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hx i) hB

omit [DecidableEq ι] in
theorem originalRealColsMul944 (X Y:Matrix ι ι ℝ) (A B:ℝ) (hA:0≤A)
    (hx:∀ j,∑ i,|X i j|≤A) (hy:∀ j,∑ i,|Y i j|≤B) :
    ∀ j,∑ i,|(X*Y) i j|≤A*B := by
  intro j
  have h:=originalRealRowsMul944 Yᵀ Xᵀ B A hA hy hx j
  rwa [←Matrix.transpose_mul,mul_comm B A] at h

omit [DecidableEq ι] in
theorem originalRealSymRow944 (M:Matrix ι ι ℝ) (B:ℝ)
    (hr:∀ i,∑ j,|M i j|≤B) (hc:∀ j,∑ i,|M i j|≤B) :
    (∀ i,∑ j,|((1/2:ℝ) • (M+Mᴴ)) i j|≤B) ∧
    (∀ j,∑ i,|((1/2:ℝ) • (M+Mᴴ)) i j|≤B) := by
  have hp(i j:ι):|((1/2:ℝ) • (M+Mᴴ)) i j|≤
      (|M i j|+|M j i|)/2:=by
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.conjTranspose_apply,star_trivial]
    rw [abs_mul,abs_of_nonneg (by norm_num: (0:ℝ)≤1/2)]
    have h:=abs_add_le (M i j) (M j i)
    linarith
  constructor
  · intro i
    calc
      _≤∑ j,(|M i j|+|M j i|)/2:=Finset.sum_le_sum fun j _=>hp i j
      _≤_:=by rw [←Finset.sum_div,Finset.sum_add_distrib]; linarith [hr i,hc i]
  · intro j
    calc
      _≤∑ i,(|M i j|+|M j i|)/2:=Finset.sum_le_sum fun i _=>hp i j
      _≤_:=by rw [←Finset.sum_div,Finset.sum_add_distrib]; linarith [hc j,hr j]

theorem originalActualSelectedCovarianceBudget944 (A R:Matrix ι ι ℝ) (hA:A.PosDef)
    {k K B e:ℝ} (hk:0<k) (hB:0≤B) (he:0≤e) (hs:B*e≤k/2)
    (hlo:(A⁻¹-k • (1:Matrix ι ι ℝ)).PosSemidef)
    (hhi:(K • (1:Matrix ι ι ℝ)-A⁻¹).PosSemidef)
    (hBr:∀ i,∑ j,|A⁻¹ i j|≤B) (hBc:∀ j,∑ i,|A⁻¹ i j|≤B)
    (hEr:∀ i,∑ j,|(A*R-1) i j|≤e) (hEc:∀ j,∑ i,|(A*R-1) i j|≤e) :
    let C:=(1/2:ℝ) • (R+Rᴴ)
    C.PosDef ∧ (C-(k/2) • (1:Matrix ι ι ℝ)).PosSemidef ∧
    ((K+k/2) • (1:Matrix ι ι ℝ)-C).PosSemidef := by
  intro C
  let M:=A⁻¹*(A*R-1)
  have hb:(A⁻¹)ᴴ=A⁻¹:=hA.inv.1
  have hD:C-A⁻¹=(1/2:ℝ) • (M+Mᴴ):=by
    rw [originalSelectedSymCovariance944 A R hA]
    rw [show Mᴴ=(A*R-1)ᴴ*A⁻¹ from by rw [show M=A⁻¹*(A*R-1) from rfl,Matrix.conjTranspose_mul,hb]]
  have hr:=originalRealRowsMul944 _ _ B e he hBr hEr
  have hc:=originalRealColsMul944 _ _ B e hB hBc hEc
  have ⟨hr',hc'⟩:=originalRealSymRow944 M (B*e) hr hc
  apply originalSelectedCovariancePositive944 A R hA hk hlo hhi
  · intro i
    change (∑ j,|(C-A⁻¹) i j|)≤_
    rw [hD]
    exact (hr' i).trans hs
  · intro j
    change (∑ i,|(C-A⁻¹) i j|)≤_
    rw [hD]
    exact (hc' j).trans hs

#print axioms originalRealRowsMul944
#print axioms originalRealColsMul944
#print axioms originalRealSymRow944
#print axioms originalActualSelectedCovarianceBudget944
end
end XuGap
