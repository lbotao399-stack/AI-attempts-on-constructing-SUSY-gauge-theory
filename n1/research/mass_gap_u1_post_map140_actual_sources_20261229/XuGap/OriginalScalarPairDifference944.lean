import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Actual stationary scalar quadratic ordinary orientation-pair roster.
One canonical same-orientation pair is subtracted using the literal
zero ordinary moment. The winding roster is NOT included here. -/
namespace XuGap
open scoped BigOperators
noncomputable section
variable {I Q:Type*} [Fintype I] [Fintype Q]

def originalCurvaturePairRowCost944 (w x:Q→ℝ):ℝ:=∑ q,|x q| *w q
def originalCurvaturePairCost944 (w:Q→ℝ) (K:Q→Q→ℝ):ℝ:=
  ∑ q,∑ r,|K q r| *(w q*w r)

omit [Fintype I] in
theorem originalCurvaturePairProductCost944 (w x y:Q→ℝ):
    originalCurvaturePairCost944 w (fun q r=>x q*y r)=
      originalCurvaturePairRowCost944 w x*originalCurvaturePairRowCost944 w y:=by
  unfold originalCurvaturePairCost944 originalCurvaturePairRowCost944
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro q hq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro r hr
  rw [abs_mul]
  ring

omit [Fintype I] in
theorem originalCurvaturePairDifferenceCost944 (w x y x0 y0:Q→ℝ) (hw:∀ q,0≤w q):
    originalCurvaturePairCost944 w (fun q r=>x q*y r-x0 q*y0 r)≤
      originalCurvaturePairRowCost944 w (fun q=>x q-x0 q)*originalCurvaturePairRowCost944 w y+
      originalCurvaturePairRowCost944 w x0*originalCurvaturePairRowCost944 w (fun q=>y q-y0 q):=by
  rw [←originalCurvaturePairProductCost944,←originalCurvaturePairProductCost944]
  unfold originalCurvaturePairCost944
  simp only [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro q hq
  apply Finset.sum_le_sum; intro r hr
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hw q) (hw r))
  rw [show x q*y r-x0 q*y0 r=(x q-x0 q)*y r+x0 q*(y r-y0 r) by ring]
  exact abs_add_le _ _

omit [Fintype Q] in
theorem originalScalarOrdinaryMomentPair944 (c:I→ℝ) (x y:I→Q→ℝ) (x0 y0:Q→ℝ)
    (hzero:∑ i,c i=0) (q r:Q):
    (∑ i,c i*(x i q*y i r))=∑ i,c i*(x i q*y i r-x0 q*y0 r):=by
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  rw [←Finset.sum_mul,hzero,zero_mul,sub_zero]

theorem originalScalarOrdinaryPairBudget944 (c u:I→ℝ) (w:Q→ℝ)
    (x y:I→Q→ℝ) (x0 y0:Q→ℝ) (hzero:∑ i,c i=0) (hw:∀ q,0≤w q)
    (C:ℝ) (hrow:∀ i,originalCurvaturePairCost944 w
      (fun q r=>x i q*y i r-x0 q*y0 r)≤C*u i):
    originalCurvaturePairCost944 w (fun q r=>∑ i,c i*(x i q*y i r))≤
      C*(∑ i,|c i| *u i):=by
  unfold originalCurvaturePairCost944
  simp_rw [originalScalarOrdinaryMomentPair944 c x y x0 y0 hzero]
  calc
    _≤∑ q,∑ r,∑ i,|c i*(x i q*y i r-x0 q*y0 r)| *(w q*w r):=by
      apply Finset.sum_le_sum; intro q hq
      apply Finset.sum_le_sum; intro r hr
      rw [←Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hw q) (hw r))
      simpa only [Real.norm_eq_abs] using (norm_sum_le Finset.univ (fun i:I=>c i*(x i q*y i r-x0 q*y0 r)))
    _=∑ i,|c i| *originalCurvaturePairCost944 w (fun q r=>x i q*y i r-x0 q*y0 r):=by
      unfold originalCurvaturePairCost944
      simp only [abs_mul,Finset.mul_sum]
      simp_rw [mul_assoc]
      calc
        _=∑ q:Q,∑ i:I,∑ r:Q,|c i| * (|x i q*y i r-x0 q*y0 r| * (w q*w r)):=
          Finset.sum_congr rfl fun _ _=>Finset.sum_comm
        _=∑ i:I,∑ q:Q,∑ r:Q,|c i| * (|x i q*y i r-x0 q*y0 r| * (w q*w r)):=Finset.sum_comm
    _≤∑ i,|c i| *(C*u i):=Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hrow i) (abs_nonneg _)
    _=C*(∑ i,|c i| *u i):=by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

#print axioms originalCurvaturePairProductCost944
#print axioms originalCurvaturePairDifferenceCost944
#print axioms originalScalarOrdinaryMomentPair944
#print axioms originalScalarOrdinaryPairBudget944
end
end XuGap
