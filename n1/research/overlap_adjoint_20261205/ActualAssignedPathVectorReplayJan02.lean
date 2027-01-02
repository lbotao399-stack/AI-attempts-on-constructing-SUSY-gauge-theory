import ActualOldPhysicalAssignmentPullTransportVector432

/-! Same selected original dependent path assignment. Equality is
needed only on the actual open and send labels d selects. Accept is
the original scalar 1, and all record masks/signs, output collisions
and numbered order remain exact. Source candidate. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
open XuGap.ActualWickGeneratedBase851 XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualWickRecordDecoration851 XuGap.ActualWickOrderedRecords851
open XuGap.ActualGeneratedPathRow851 XuGap.ActualOrderedPathProduct851
open scoped BigOperators
noncomputable section
variable {K Out Read:Type}[Fintype K][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪K)
variable {O O' O'':PathMatrix K Out}{C C' C'':PathMatrix K K}
variable {o:ActualPathReadRegistry432 O Read}{o':ActualPathReadRegistry432 O' Read}
  {o'':ActualPathReadRegistry432 O'' Read}
variable {c:ActualPathReadRegistry432 C Read}{c':ActualPathReadRegistry432 C' Read}
  {c'':ActualPathReadRegistry432 C'' Read}
variable {agree agree':Read→Prop}
local instance (i:Fin n):Fintype (OpenOccurrence key O i):=by
  letI:∀out:Out,Fintype (O.Path (key i) out):=fun out=>O.finite (key i) out
  infer_instance
local instance (i:Fin n)(j:K):Fintype (C.Path (key i) j):=C.finite (key i) j
local instance (i:Fin n):Fintype (OpenOccurrence key O' i):=by
  letI:∀out:Out,Fintype (O'.Path (key i) out):=fun out=>O'.finite (key i) out
  infer_instance
local instance (i:Fin n)(j:K):Fintype (C'.Path (key i) j):=C'.finite (key i) j
local instance (i:Fin n):Fintype (OpenOccurrence key O'' i):=by
  letI:∀out:Out,Fintype (O''.Path (key i) out):=fun out=>O''.finite (key i) out
  infer_instance
local instance (i:Fin n)(j:K):Fintype (C''.Path (key i) j):=C''.finite (key i) j

theorem actualSelectedPathPayloadReplayJan02
    (a a':∀i,OpenOccurrence key O i→ℂ)
    (c0 c0':∀i j,C.Path (key i) (key j)→ℂ)
    (d:ActualPhysicalAssignment key O C)(h:ℝ)(out:Finset Out)
    (hO:∀i p,d i=.inl p→a i p=a' i p)
    (hC:∀i j p,d i=.inr (.inl ⟨j,p⟩)→c0 i j p=c0' i j p):
    generatedActualPayload a c0 (fun _ p=>p.1) h out d=
      generatedActualPayload a' c0' (fun _ p=>p.1) h out d:=by
  classical
  unfold generatedActualPayload
  apply Finset.sum_congr rfl
  intro t ht
  unfold actualRecordPathRead
  apply congrArg (fun V=>actualOutputCoefficient out (t.sign • V))
  apply congrArg (actualOrderedProduct n)
  funext i
  rcases hd:d i with p|⟨p|p⟩
  · simp [markedSlotValue,assignedTrueKernel,hd,hO i p hd]
  · rcases p with ⟨j,p⟩
    simp [markedSlotValue,assignedTrueKernel,hd,hC i j p hd]
  · simp [markedSlotValue,assignedTrueKernel,hd]

/-- Pull the two actual numeric banks onto the SAME master label
before comparing their selected coefficients. No equality of all
unchosen path values or arbitrary shape-numeric closure. -/
theorem actualSelectedTransportedPathVectorReplayJan02
    (ho:ActualFinitePathReadAgreement432 o o' agree)
    (hc:ActualFinitePathReadAgreement432 c c' agree)
    (ho':ActualFinitePathReadAgreement432 o o'' agree')
    (hc':ActualFinitePathReadAgreement432 c c'' agree')
    (d:ActualPhysicalAssignment key O C)(h:ℝ)
    (hO:∀i p,d i=.inl p→
      O'.coef (key i) p.1 (ho.shape (key i) p.1 p.2)=
      O''.coef (key i) p.1 (ho'.shape (key i) p.1 p.2))
    (hC:∀i j p,d i=.inr (.inl ⟨j,p⟩)→
      C'.coef (key i) (key j) (hc.shape (key i) (key j) p)=
      C''.coef (key i) (key j) (hc'.shape (key i) (key j) p)):
    actualPathAssignmentVector key O' C' h (actualPhysicalAssignmentTransport432 key ho hc d)=
      actualPathAssignmentVector key O'' C'' h (actualPhysicalAssignmentTransport432 key ho' hc' d):=by
  classical
  rw [←actualOldPulledVector_eq_transported432 key ho hc d h,
    ←actualOldPulledVector_eq_transported432 key ho' hc' d h]
  apply (actualOutputBasis (O:=Out)).repr.injective
  ext out
  change actualOutputCoefficient out _=actualOutputCoefficient out _
  rw [actualChartGeneratedVector_coeff432,actualChartGeneratedVector_coeff432]
  exact actualSelectedPathPayloadReplayJan02 key
    (actualPhysicalOpenPullCoeff432 key ho) (actualPhysicalOpenPullCoeff432 key ho')
    (actualPhysicalPairPullCoeff432 key hc) (actualPhysicalPairPullCoeff432 key hc') d h out hO hC

end
end Step17Source.Occupied.Marked
