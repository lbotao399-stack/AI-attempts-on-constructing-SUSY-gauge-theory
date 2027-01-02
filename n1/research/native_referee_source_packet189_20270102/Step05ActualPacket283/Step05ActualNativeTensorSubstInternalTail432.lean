import Step05ActualNativeTensorSubstitution432
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
variable {R I J X:Type}[Fintype I][Fintype J][PseudoMetricSpace X]
theorem rawTopNativeTensorInternalTupleTail432{k:ℕ}(r0:R→X)(i0:I→X)
    (ρ B D:ℝ)(hρ:0≤ρ)(T:R→(Fin k→I)→ℝ)(r:R)(W:Finset (Fin k→I))
    (hRoot:∑q:Fin k→I,rawTopNativeTensorRootWeight432 r0 i0 ρ T r q≤B)
    (hFar:∀q∈W,∃s:Fin k,D≤dist (r0 r) (i0 (q s))):
    ∑q∈W,|T r q|≤B*Real.exp (-ρ*D):=by
  classical
  have hw(q:Fin k→I)(hq:q∈W):Real.exp (ρ*D)≤∏t:Fin k,Real.exp (ρ*dist (r0 r) (i0 (q t))):=by
    obtain ⟨s,hs⟩:=hFar q hq
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hρ)).trans ?_
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ s)]
    have hh:1≤∏t∈(Finset.univ:Finset (Fin k)).erase s,Real.exp (ρ*dist (r0 r) (i0 (q t))):=by
      calc
        1=∏t∈(Finset.univ:Finset (Fin k)).erase s,(1:ℝ):=by simp
        _≤_:=Finset.prod_le_prod (fun _ _=>zero_le_one) (fun _ _=>Real.one_le_exp (mul_nonneg hρ dist_nonneg))
    exact le_mul_of_one_le_left (Real.exp_nonneg _) hh
  calc
    _≤∑q∈W,rawTopNativeTensorRootWeight432 r0 i0 ρ T r q*Real.exp (-ρ*D):=by
      apply Finset.sum_le_sum
      intro q hq
      unfold rawTopNativeTensorRootWeight432
      have hh:=mul_le_mul_of_nonneg_right (hw q hq) (Real.exp_nonneg (-ρ*D))
      have he:Real.exp (ρ*D)*Real.exp (-ρ*D)=1:=by rw [←Real.exp_add];simp
      rw [he] at hh
      simpa only [mul_assoc] using le_mul_of_one_le_right (abs_nonneg (T r q)) hh
    _≤_:=by
      rw [←Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun q _ _=>by unfold rawTopNativeTensorRootWeight432;positivity)).trans hRoot

theorem rawTopNativeTensorSubstInternalTail432{k:ℕ}(r0:R→X)(i0:I→X)
    (ρ B D K:ℝ)(hρ:0≤ρ)(hK:0≤K)(T:R→(Fin k→I)→ℝ)(A:Matrix I J ℝ)(r:R)(j:Fin k→J)
    (W:Finset (Fin k→I))
    (hRoot:∑q:Fin k→I,rawTopNativeTensorRootWeight432 r0 i0 ρ T r q≤B)
    (hFar:∀q∈W,∃s:Fin k,D≤dist (r0 r) (i0 (q s)))(hA:∀i j,|A i j|≤K):
    |∑q∈W,T r q*∏s:Fin k,A (q s) (j s)|≤B*K^k*Real.exp (-ρ*D):=by
  calc
    _≤∑q∈W,|T r q*∏s:Fin k,A (q s) (j s)|:=Finset.abs_sum_le_sum_abs ..
    _≤∑q∈W,|T r q| *K^k:=by
      apply Finset.sum_le_sum
      intro q _
      rw [abs_mul,Finset.abs_prod]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _≤∏s:Fin k,K:=Finset.prod_le_prod (fun _ _=>abs_nonneg _) (fun _ _=>hA _ _)
        _=_:=by simp
    _≤_:=by
      rw [←Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right (rawTopNativeTensorInternalTupleTail432 r0 i0 ρ B D hρ T r W hRoot hFar) (pow_nonneg hK _)).trans_eq (by ring)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTensorInternalTupleTail432
#print axioms Step17Source.Occupied.Marked.rawTopNativeTensorSubstInternalTail432
