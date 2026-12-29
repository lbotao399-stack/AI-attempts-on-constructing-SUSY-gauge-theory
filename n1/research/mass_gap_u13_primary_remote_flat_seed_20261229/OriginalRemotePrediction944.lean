import XuGap.OriginalSelectedCovarianceBudget944

/-! Literal original remote prediction identity (November Lemma 10.8).
The same Rtilde column window reads residual only inside O_e;
the same E=AR-I is the exterior error. No global small-field
assumption on the residual outside the selected window. -/
namespace XuGap
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem originalRemotePredictionIdentity944 (A R:Matrix ι ι ℝ) (hA:Aᵀ=A)
    (j z:ι→ℝ) :
    -(Rᵀ*ᵥ j)-z = -(Rᵀ*ᵥ (A*ᵥ z+j))+(A*R-1)ᵀ*ᵥ z := by
  rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.transpose_sub,Matrix.transpose_mul,
    hA,Matrix.transpose_one,Matrix.sub_mulVec,Matrix.one_mulVec]
  abel

omit [DecidableEq ι] in
theorem originalRemoteRestrictedRead944 (R:Matrix ι ι ℝ) (O:Finset ι) (i:ι)
    (hR:∀ k∉O,R k i=0) (x:ι→ℝ)
    (K B:ℝ) (hB:0≤B)
    (hrow:∑ k,|R k i|≤K) (hlocal:∀ k∈O,|x k|≤B) :
    |(Rᵀ*ᵥ x) i|≤K*B:=by
  rw [Matrix.mulVec,dotProduct]
  simp only [Matrix.transpose_apply]
  calc
    _≤∑ k,|R k i*x k|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ k,|R k i| * B:=by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk:k∈O
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hlocal k hk) (abs_nonneg _)
      · simp [hR k hk]
    _≤_:=by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hrow hB

theorem originalRemotePredictionBound944 (A R:Matrix ι ι ℝ) (hA:Aᵀ=A)
    (j z:ι→ℝ) (O:ι→Finset ι) (hR:∀ i k,k∉O i→R k i=0)
    (K D t delta:ℝ) (ht:0≤t) (hdelta:0≤delta)
    (hr:∀ i,∑ k,|R k i|≤K)
    (he:∀ i,∑ k,|(A*R-1) k i|≤D)
    (hz:∀ k,|z k|≤t)
    (hlocal:∀ i k,k∈O i→|(A*ᵥ z+j) k|≤delta) :
    ∀ i,|(-(Rᵀ*ᵥ j)-z) i|≤K*delta+D*t := by
  intro i
  rw [originalRemotePredictionIdentity944 A R hA j z]
  simp only [Pi.add_apply,Pi.neg_apply]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact add_le_add
    (originalRemoteRestrictedRead944 R (O i) i (hR i) (A*ᵥ z+j) K delta hdelta (hr i) (hlocal i))
    (originalRemoteRestrictedRead944 (A*R-1) Finset.univ i
      (fun k hk=>(hk (Finset.mem_univ k)).elim) z D t ht (he i) (fun k _=>hz k))

#print axioms originalRemotePredictionIdentity944
#print axioms originalRemoteRestrictedRead944
#print axioms originalRemotePredictionBound944
end
end XuGap
