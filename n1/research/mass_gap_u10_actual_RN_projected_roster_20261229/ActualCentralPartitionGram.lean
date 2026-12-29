import XuGap.ActualCommonCentralSpectralState
noncomputable section
open Set
open scoped InnerProductSpace BigOperators
namespace XuGap
variable {H I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (p:I→H→L[ℂ]H)
  (ha:∀ i,ContinuousLinearMap.adjoint (p i)=p i)
  (hi:∀ i,p i*p i=p i)
  (ho:∀ i j,i≠j→p i*p j=0)
  (s:Finset I)

include ha hi ho in
/-- Exact simple-section Gram for the literal disjoint spectral projections.
Here u and v may be different finite linear combinations of the original word
roster on each partition cell. The global projection coefficients are the
original ν_ij(B), not newly chosen fiber data. -/
theorem actualCentralPartitionGram (u v:I→H):
    ⟪∑ i∈s,p i (u i),∑ j∈s,p j (v j)⟫_ℂ=
      ∑ i∈s,⟪u i,p i (v i)⟫_ℂ:=by
  classical
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro i hmem
  rw [inner_sum,Finset.sum_eq_single i]
  · exact actualCentralProjectionMatrix (p i) (ha i) (hi i) (u i) (v i)
  · intro j _ hj
    rw [←ContinuousLinearMap.adjoint_inner_right,ha i,←ContinuousLinearMap.mul_apply,
      ho i j (Ne.symm hj),ContinuousLinearMap.zero_apply,inner_zero_right]
  · intro h
    exact (h hmem).elim

omit [CompleteSpace H] in
/-- Localized original Gram bound for each projected cell, the exact
inequality from which RN density inequalities follow. -/
theorem actualCentralProjection_localBound (P B:H→L[ℂ]H) (h:Commute P B) (u:H):
    ‖P (B u)‖≤‖B‖*‖P u‖:=by
  rw [←ContinuousLinearMap.mul_apply,h.eq,ContinuousLinearMap.mul_apply]
  exact B.le_opNorm _

#print axioms XuGap.actualCentralPartitionGram
#print axioms XuGap.actualCentralProjection_localBound
end XuGap
