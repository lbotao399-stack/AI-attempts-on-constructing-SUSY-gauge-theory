import Step05ActualNativeRootPinAlgebra432

/-! Fix every numbered external physical mark in a genuine rooted
tensor. The same full single-pin bound pays the complete sum over
roots and its exponentially weighted tail, not a root count. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {R I X:Type}[Fintype R][Fintype I][DecidableEq I][PseudoMetricSpace X]
variable {k:ℕ}

theorem rawTopNativeFixedNumberedRootMass432(r0:R→X)(i0:I→X)(ρ:ℝ)(hρ:0≤ρ)
    (T:R→(Fin k→I)→ℝ)(B:ℝ)(s:Fin k)(q:Fin k→I)
    (hPin:rawTopNativePinnedTensorMass432 r0 i0 ρ T s (q s)≤B):
    (∑r:R,Real.exp (ρ*dist (r0 r) (i0 (q s)))*|T r q|)≤B:=by
  have hW(r:R):Real.exp (ρ*dist (r0 r) (i0 (q s)))≤
      ∏t:Fin k,Real.exp (ρ*dist (r0 r) (i0 (q t))) :=by
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ s)]
    have h:1≤∏t∈(Finset.univ:Finset (Fin k)).erase s,Real.exp (ρ*dist (r0 r) (i0 (q t))):=
      by
        calc
          1=∏t∈(Finset.univ:Finset (Fin k)).erase s,(1:ℝ):=by simp
          _≤_:=Finset.prod_le_prod (fun _ _=>zero_le_one) (fun _ _=>Real.one_le_exp (mul_nonneg hρ dist_nonneg))
    exact le_mul_of_one_le_left (Real.exp_nonneg _) h
  calc
    _≤∑r:R,rawTopNativeTensorRootWeight432 r0 i0 ρ T r q:=by
      apply Finset.sum_le_sum;intro r _
      unfold rawTopNativeTensorRootWeight432
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hW r) (abs_nonneg _)
    _≤rawTopNativePinnedTensorMass432 r0 i0 ρ T s (q s):=by
      unfold rawTopNativePinnedTensorMass432
      apply Finset.sum_le_sum;intro r _
      have h:=Finset.single_le_sum (f:=fun p:Fin k→I=>if p s=q s then rawTopNativeTensorRootWeight432 r0 i0 ρ T r p else 0)
        (fun p _=>by split <;> (try unfold rawTopNativeTensorRootWeight432) <;> positivity) (Finset.mem_univ q)
      simpa using h
    _≤_:=hPin

theorem rawTopNativeFixedNumberedRootTail432(r0:R→X)(i0:I→X)(ρ:ℝ)(hρ:0≤ρ)
    (T:R→(Fin k→I)→ℝ)(B D:ℝ)(s:Fin k)(q:Fin k→I)(W:Finset R)
    (hPin:rawTopNativePinnedTensorMass432 r0 i0 ρ T s (q s)≤B)
    (hFar:∀r∈W,D≤dist (r0 r) (i0 (q s))):
    (∑r∈W,|T r q|)≤B*Real.exp (-ρ*D):=by
  have h:=rawTopNativeFixedNumberedRootMass432 r0 i0 ρ hρ T B s q hPin
  calc
    _≤∑r∈W,(Real.exp (ρ*dist (r0 r) (i0 (q s)))*|T r q|)*Real.exp (-ρ*D):=by
      apply Finset.sum_le_sum;intro r hr
      rw [show Real.exp (ρ*dist (r0 r) (i0 (q s)))*|T r q| * Real.exp (-ρ*D)=
        Real.exp (ρ*dist (r0 r) (i0 (q s)) + (-ρ*D))*|T r q| by rw [Real.exp_add];ring]
      exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left (hFar r hr) hρ]))
    _≤_:=by
      rw [←Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun r _ _=>by positivity)).trans h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFixedNumberedRootMass432
#print axioms Step17Source.Occupied.Marked.rawTopNativeFixedNumberedRootTail432
