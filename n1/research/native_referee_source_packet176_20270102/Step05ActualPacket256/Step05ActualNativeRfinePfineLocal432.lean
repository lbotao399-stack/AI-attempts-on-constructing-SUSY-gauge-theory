import Step05ReboundOriginalL0Core432
import Step05ActualNativeRfineWeighted432
import Step05ActualNativeLiftedBasisNoAlias432

/-! Literal local original gauge completion rectangular factor
Rfineᵀ Pfine. The fine column is precisely the original two-endpoint
incidence, while every coarse frame column vanishes. Its physical
lifted entry stabilizes exactly once the true endpoints do not alias. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators
variable (N M:ℕ+)
local instance :NeZero N.val:=⟨N.ne_zero⟩
local instance :NeZero M.val:=⟨M.ne_zero⟩

theorem rawTopNativeRfinePfineEntry432(q:RawTopOriginalGaugeSite432 N)(i:RawTopOriginalJointTangent432 N M):
    ((rawTopOriginalRfine432 N)ᵀ*rawTopOriginalPfine432 N M) q i=
      match i with
      | .inl e=>rawTopOriginalRfine432 N e q
      | .inr _=>0:=by
  classical
  cases i with
  | inl e=>
    rw [Matrix.mul_apply]
    unfold rawTopOriginalPfine432
    simp [Matrix.transpose_apply,Finset.sum_ite_eq']
  | inr e=>
    rw [Matrix.mul_apply]
    unfold rawTopOriginalPfine432
    simp

theorem rawTopNativeRfineLiftedEntry432(P:ℕ)(hP:2*P<N.val)(x y:LiftVector)(j:Fin 4)(c d:Fin 3)
    (hx:∀i,|x i|≤(P:ℤ))(hy:∀i,|y i|≤(P:ℤ))
    (hz:∀i,|rawTopNativeLiftedStepEnd432 x (.inl j) i|≤(P:ℤ)):
    rawTopOriginalRfine432 N ((rawTopNativePeriodizeLiftSite432 (n:=N.val) x,j),c)
      (rawTopNativePeriodizeLiftSite432 (n:=N.val) y,d)=
      if c=d then (if x=y then 1 else 0)-(if rawTopNativeLiftedStepEnd432 x (.inl j)=y then 1 else 0) else 0:=by
  have hxy:rawTopNativePeriodizeLiftSite432 (n:=N.val) x=rawTopNativePeriodizeLiftSite432 (n:=N.val) y↔x=y:=
    ⟨rawTopNativeLiftSiteNoAlias432 P hP x y hx hy,fun h=>congrArg _ h⟩
  have hzy:advance (rawTopNativePeriodizeLiftSite432 (n:=N.val) x) j=
      rawTopNativePeriodizeLiftSite432 (n:=N.val) y↔rawTopNativeLiftedStepEnd432 x (.inl j)=y:=by
    change stepEnd (rawTopNativePeriodizeLiftSite432 (n:=N.val) x) (.inl j)=_↔_
    rw [←rawTopNativePeriodizedStepEnd432]
    exact ⟨rawTopNativeLiftSiteNoAlias432 P hP _ _ hz hy,fun h=>congrArg _ h⟩
  unfold rawTopOriginalRfine432
  simp only [hxy,hzy]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeRfinePfineEntry432
#print axioms Step17Source.Occupied.Marked.rawTopNativeRfineLiftedEntry432
