import Mathlib
namespace XuGap.ActualMagneticGroupedDefect
noncomputable section
open scoped BigOperators

variable {I R S A:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype S]
  [NormedAddCommGroup A]

/-- A product path list is assigned to its one actual endpoint.
Periodization can identify endpoints but never duplicates the
summed pair. Group before taking the absolute row. -/
theorem endpoint_group_bound (w:I→ℝ) (hw:∀ i,0≤w i) (endpt:R→S→I)
    (D:R→S→A) :
    ∑ j:I,w j*‖∑ r:R,∑ s:S,if endpt r s=j then D r s else 0‖ ≤
      ∑ r:R,∑ s:S,w (endpt r s)*‖D r s‖ := by
  calc
    _ ≤ ∑ j:I, w j * (∑ r:R,∑ s:S,‖if endpt r s=j then D r s else 0‖) := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (hw j)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r _=>norm_sum_le _ _))
    _ = ∑ r:R,∑ s:S,∑ j:I,w j*‖if endpt r s=j then D r s else 0‖ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      funext r
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro s hs
      simp only [apply_ite Norm.norm,norm_zero,mul_ite,mul_zero]
      rw [Finset.sum_ite_eq]
      simp

/-- Actual finite product error after exact convolution subtraction.
The endpoint assignment, the actual path discrepancy, and exponential
length weights enter the same absolute sum. -/
theorem grouped_second_moment (w:I→ℝ) (hw:∀ i,0≤w i) (endpt:R→S→I)
    (D:R→S→A) (α:R→ℝ) (β:S→ℝ) (l:R→ℝ) (m:S→ℝ) (δ:ℝ)
    (hα:∀ r:R,0≤α r) (hβ:∀ s:S,0≤β s) (hδ:0≤δ)
    (hD:∀ (r:R) (s:S),w (endpt r s)*‖D r s‖≤δ*α r*β s*(l r+m s)^2) :
    ∑ j:I,w j*‖∑ r:R,∑ s:S,if endpt r s=j then D r s else 0‖ ≤
      2*δ*((∑ r:R,α r*(l r)^2)*(∑ s:S,β s)+(∑ r:R,α r)*(∑ s:S,β s*(m s)^2)) := by
  refine (endpoint_group_bound w hw endpt D).trans ?_
  calc
    _≤∑ r:R,∑ s:S,δ*α r*β s*(l r+m s)^2:=Finset.sum_le_sum (fun r _=>Finset.sum_le_sum (fun s _=>hD r s))
    _≤∑ r:R,∑ s:S,2*δ*(α r*(l r)^2*β s+α r*(β s*(m s)^2)) := by
      apply Finset.sum_le_sum
      intro r hr
      apply Finset.sum_le_sum
      intro s hs
      have hsquare : (l r+m s)^2≤2*((l r)^2+(m s)^2) := by nlinarith [sq_nonneg (l r-m s)]
      have h := mul_le_mul_of_nonneg_left hsquare (mul_nonneg (mul_nonneg hδ (hα r)) (hβ s))
      nlinarith only [h]
    _=_:=by
      simp_rw [mul_add,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]

variable {K:Type*} [CompleteSpace A]

omit [CompleteSpace A] in
/-- The same endpoint grouping works for the full lifted infinite sum.
The weighted absolute series majorant controls both summability and
the exchange of the finite periodic endpoint sum with the lift. -/
theorem infinite_endpoint_group_bound (w:I→ℝ) (hw:∀ i,1≤w i)
    (endpt:K→I) (D:K→A)
    (hs:Summable (fun k:K=>w (endpt k)*‖D k‖)) :
    ∑ j:I,w j*‖∑' k:K,if endpt k=j then D k else 0‖ ≤
      ∑' k:K,w (endpt k)*‖D k‖ := by
  have hn (k:K) : ‖D k‖≤w (endpt k)*‖D k‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw (endpt k)) (norm_nonneg _)
  have hnorm : Summable (fun k:K=>‖D k‖) :=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hn hs
  have hbranch (j:I) : Summable (fun k:K=>‖if endpt k=j then D k else 0‖) := by
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hnorm
    intro k
    by_cases h:endpt k=j <;> simp [h]
  have hbranchW (j:I) : Summable (fun k:K=>w j*‖if endpt k=j then D k else 0‖) :=
    (hbranch j).mul_left (w j)
  calc
    _ ≤ ∑ j:I,w j*∑' k:K,‖if endpt k=j then D k else 0‖ := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hbranch j)) ((by norm_num : (0:ℝ)≤1).trans (hw j))
    _ = ∑ j:I,∑' k:K,w j*‖if endpt k=j then D k else 0‖ := by
      apply Finset.sum_congr rfl
      intro j hj
      exact ((hbranch j).tsum_mul_left (w j)).symm
    _ = ∑' k:K,∑ j:I,w j*‖if endpt k=j then D k else 0‖ :=
      (Summable.tsum_finsetSum (fun j _=>hbranchW j)).symm
    _ = _ := by
      apply tsum_congr
      intro k
      simp only [apply_ite Norm.norm,norm_zero,mul_ite,mul_zero]
      rw [Finset.sum_ite_eq]
      simp

omit [CompleteSpace A] in
/-- A genuinely convergent double lifted path error is paid by the
same two second moments independently of the period. -/
theorem infinite_grouped_second_moment {X Y:Type*}
    (w:I→ℝ) (hw:∀ i,1≤w i) (endpt:X×Y→I) (D:X×Y→A)
    (α:X→ℝ) (β:Y→ℝ) (l:X→ℝ) (m:Y→ℝ) (δ:ℝ)
    (hα:∀ r:X,0≤α r) (hβ:∀ s:Y,0≤β s) (hδ:0≤δ)
    (hα0:Summable α) (hβ0:Summable β)
    (hα2:Summable (fun r=>α r*(l r)^2)) (hβ2:Summable (fun s=>β s*(m s)^2))
    (hD:∀ p:X×Y,w (endpt p)*‖D p‖≤δ*α p.1*β p.2*(l p.1+m p.2)^2) :
    ∑ j:I,w j*‖∑' p:X×Y,if endpt p=j then D p else 0‖ ≤
      2*δ*((∑' r:X,α r*(l r)^2)*(∑' s:Y,β s)+(∑' r:X,α r)*(∑' s:Y,β s*(m s)^2)) := by
  let a2 (r:X) := α r*(l r)^2
  let b2 (s:Y) := β s*(m s)^2
  have ha2 (r:X) : 0≤a2 r := mul_nonneg (hα r) (sq_nonneg _)
  have hb2 (s:Y) : 0≤b2 s := mul_nonneg (hβ s) (sq_nonneg _)
  have hs1 : Summable (fun p:X×Y=>a2 p.1*β p.2) :=
    summable_mul_of_summable_norm (by simpa only [Real.norm_eq_abs,abs_of_nonneg (ha2 _)] using hα2)
      (by simpa only [Real.norm_eq_abs,abs_of_nonneg (hβ _)] using hβ0)
  have hs2 : Summable (fun p:X×Y=>α p.1*b2 p.2) :=
    summable_mul_of_summable_norm (by simpa only [Real.norm_eq_abs,abs_of_nonneg (hα _)] using hα0)
      (by simpa only [Real.norm_eq_abs,abs_of_nonneg (hb2 _)] using hβ2)
  have hs : Summable (fun p:X×Y=>2*δ*(a2 p.1*β p.2+α p.1*b2 p.2)) := (hs1.add hs2).mul_left _
  have hb (p:X×Y) : w (endpt p)*‖D p‖≤2*δ*(a2 p.1*β p.2+α p.1*b2 p.2) := by
    refine (hD p).trans ?_
    have hh : (l p.1+m p.2)^2≤2*((l p.1)^2+(m p.2)^2) := by nlinarith [sq_nonneg (l p.1-m p.2)]
    have h := mul_le_mul_of_nonneg_left hh (mul_nonneg (mul_nonneg hδ (hα p.1)) (hβ p.2))
    unfold a2 b2
    nlinarith only [h]
  have hW : Summable (fun p:X×Y=>w (endpt p)*‖D p‖) :=
    Summable.of_nonneg_of_le (fun p=>mul_nonneg ((by norm_num : (0:ℝ)≤1).trans (hw (endpt p))) (norm_nonneg _)) hb hs
  refine (infinite_endpoint_group_bound w hw endpt D hW).trans ?_
  calc
    _≤_:=hW.tsum_le_tsum hb hs
    _=_:=by
      rw [(hs1.add hs2).tsum_mul_left,hs1.tsum_add hs2,←hα2.tsum_mul_tsum hβ0 hs1,←hα0.tsum_mul_tsum hβ2 hs2]

end
end XuGap.ActualMagneticGroupedDefect

#print axioms XuGap.ActualMagneticGroupedDefect.endpoint_group_bound
#print axioms XuGap.ActualMagneticGroupedDefect.grouped_second_moment
#print axioms XuGap.ActualMagneticGroupedDefect.infinite_endpoint_group_bound
#print axioms XuGap.ActualMagneticGroupedDefect.infinite_grouped_second_moment
