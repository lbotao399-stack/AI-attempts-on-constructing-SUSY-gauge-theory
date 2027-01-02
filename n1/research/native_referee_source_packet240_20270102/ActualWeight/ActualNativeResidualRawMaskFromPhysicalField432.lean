import ActualNativeResidualRawMaskedExponentialPrice432
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix ENNReal
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {I J Read X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]

/-- Actual original raw field has a global immutable zero outside the
geometric mask, by its literal evaluated path bank and original weight
dominating canonical lift. No post-sum cancellation is used. -/
theorem actualNativeRawPhysicalStructuralZero432(A:ActualCountableColorPath I J Read)
    (f:ActualNativePathField432 A X)(u:∀i j,A.Path i j→ℕ)(a:ℝ)(ha:0<a)
    (hWeight:∀i j p,A.weight i j p=Real.exp (a*(u i j p:ℝ)))
    (hDom:∀x:X,ActualNativePhysicalWeightDominatesLift432 (actualNativePathFieldAt432 A f x) a):
    ∀i j p,¬(canonicalRoute (A.lift i j p)).length≤u i j p→∀x:X,f i j p x=0:=by
  intro i j p hbad x
  by_contra hne
  have h:=hDom x i j p hne
  change Real.exp (a*(actualOldNativeBandLiftLength432 (A.lift i j p):ℝ))≤A.weight i j p at h
  rw [hWeight] at h
  unfold actualOldNativeBandLiftLength432 at h
  rw [←canonicalRoute_length] at h
  apply hbad
  exact_mod_cast le_of_mul_le_mul_left (Real.exp_le_exp.mp h) ha

theorem actualNativeRawPhysicalMaskedFieldBound432(A:ActualCountableColorPath I J Read)
    (f:ActualNativePathField432 A X)(P:ActualNativeCommonPathJetEnvelope432 A)(s:Set X)
    (hf:ActualNativeCommonFieldJetBound432 A f P s)(u:∀i j,A.Path i j→ℕ)(a:ℝ)(ha:0<a)
    (hWeight:∀i j p,A.weight i j p=Real.exp (a*(u i j p:ℝ)))
    (hDom:∀x:X,ActualNativePhysicalWeightDominatesLift432 (actualNativePathFieldAt432 A f x) a):
    ActualNativeCommonFieldJetBound432 A f (actualNativeStructuralMaskedEnvelope432 A P
      (fun i j p=>(canonicalRoute (A.lift i j p)).length≤u i j p)) s:=
  actualNativeStructuralMaskFieldBound432 A f P s hf _ (actualNativeRawPhysicalStructuralZero432 A f u a ha hWeight hDom)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeRawPhysicalStructuralZero432
#print axioms Step17Source.Occupied.Marked.actualNativeRawPhysicalMaskedFieldBound432
