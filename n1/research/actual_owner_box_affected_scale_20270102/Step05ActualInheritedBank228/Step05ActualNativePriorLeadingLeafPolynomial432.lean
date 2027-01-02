import Step05ActualNativePriorLeadingPhysicalTensor432

/-! Exact actual original transported curvature first coefficient
on any finite physical direction is its own complete numbered basis
polynomial. The product retains the genuine Fin k role roster. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
variable (N:ℕ+)
local instance priorPolyN:NeZero N.val:=⟨N.ne_zero⟩
local notation "V"=>RawTopPhysicalPotential432 N.val
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val

theorem rawTopNativePriorLeadingLeafPolynomial432(A:V)(x:Site N.val)(p:List Step)(i j:Fin 4)(c:Fin 3):
    rawTopPhysicalCovFaceCoeff432 A x p i j 1 c=
      ∑q:S,rawTopNativePriorLeadingLeafTensor432 N x p i j c q*A q.1 q.2:=by
  classical
  simp_rw [rawTopNativePriorLeadingLeafTensor432,rawTopPhysicalCovFaceCoeffOne432]
  unfold curl
  have hRead(e:Link N.val):∑q:S,rawTopNativePhysicalJetBasis432 q e c*A q.1 q.2=A e c:=by
    rw [Finset.sum_eq_single (e,c)]
    · simp [rawTopNativePhysicalJetBasis432]
    · intro q _ hq
      simp [rawTopNativePhysicalJetBasis432,hq,Ne.symm hq]
    · simp
  simp_rw [sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,hRead]

theorem rawTopNativePriorLeadingProductPolynomial432(k:ℕ)(A:V)(x:Site N.val)
    (p:Fin k→List Step)(i j:Fin k→Fin 4)(c:Fin k→Fin 3):
    (∏t:Fin k,rawTopPhysicalCovFaceCoeff432 A x (p t) (i t) (j t) 1 (c t))=
      ∑q:Fin k→S,(∏t:Fin k,rawTopNativePriorLeadingLeafTensor432 N x (p t) (i t) (j t) (c t) (q t))*
        ∏t:Fin k,A (q t).1 (q t).2:=by
  simp_rw [rawTopNativePriorLeadingLeafPolynomial432 N A]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.prod_mul_distrib]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorLeadingLeafPolynomial432
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorLeadingProductPolynomial432
