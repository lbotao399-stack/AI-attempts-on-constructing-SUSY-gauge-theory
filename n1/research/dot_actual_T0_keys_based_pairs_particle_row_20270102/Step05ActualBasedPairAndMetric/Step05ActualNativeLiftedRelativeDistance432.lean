import Step05ActualNativeLiftedBasisNoAlias432
import Step05ActualNativeFineGaugeAnchor432

/-! The exact native sup metric for a fixed lifted relative coordinate
has no shorter wrap once twice the actual coordinate bound is smaller
than the period. The original Laurent L1 weight is paid by four times
this genuine physical distance, not a postulated infinite metric. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable {n:ℕ}[NeZero n]
local instance liftRelativeMetric:PseudoMetricSpace (NativeSite n):=nativeCoarseMetric n

theorem rawTopNativeLiftedNativeCoord432(z:LiftVector):
    toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=n) z)=(fun a=>(z a:ZMod n)):=by
  funext a
  change ((coord (rawTopNativePeriodizeLiftSite432 (n:=n) z) a).val:ZMod n)=_
  rw [←actualA0OriginalNativeCoordinateVal432, ZMod.natCast_zmod_val]
  exact congrFun (actualA0OriginalNativeCoordSite432 (fun a=>(z a:ZMod n))) a

theorem rawTopNativeLiftedRelativeDistance432(P:ℕ)(hn:2*P<n)(z:LiftVector)
    (hz:∀a,|z a|≤(P:ℤ)):
    (∑a:Fin 4,((z a).natAbs:ℝ))≤
      4*dist (toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=n) 0))
        (toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=n) z)):=by
  classical
  let u:=toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=n) 0)
  let v:=toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=n) z)
  let d:=XuGap.ActualNativeFaceSelectorBall851.nativeSupDist u v
  have hu:u=0:=by
    unfold u
    rw [rawTopNativeLiftedNativeCoord432]
    funext a
    simp
  have hv:v=(fun a=>(z a:ZMod n)):=rawTopNativeLiftedNativeCoord432 z
  have hd:d≤P:=by
    apply Nat.find_min' (XuGap.ActualNativeFaceSelectorBall851.existsRadius u v)
    refine ⟨z,?_,hz⟩
    rw [hu,hv]
    funext a
    change (0:ZMod n)+(z a:ZMod n)=_
    exact zero_add _
  obtain ⟨w,hw,hW⟩:=XuGap.ActualNativeFaceSelectorBall851.nativeSupSpec u v
  have hWP:∀a,|w a|≤(P:ℤ):=fun a=>(hW a).trans (by exact_mod_cast hd)
  have hEq:rawTopNativePeriodizeLiftSite432 (n:=n) w=rawTopNativePeriodizeLiftSite432 (n:=n) z:=by
    have he:(fun a=>(w a:ZMod n))=(fun a=>(z a:ZMod n)):=by
      rw [hu,hv] at hw
      funext a
      have hh:=congrFun hw a
      change (0:ZMod n)+(w a:ZMod n)=(z a:ZMod n) at hh
      simpa only [zero_add] using hh
    exact congrArg actualA0OriginalNativeSiteOfCoord432 he
  have he:=rawTopNativeLiftSiteNoAlias432 P hn w z hWP hz hEq
  subst w
  change (∑a:Fin 4,((z a).natAbs:ℝ))≤4*(d:ℝ)
  calc
    _≤∑a:Fin 4,(d:ℝ):=Finset.sum_le_sum fun a _=>by
      have hh:=hW a
      rw [←Int.natCast_natAbs] at hh
      exact_mod_cast (show (z a).natAbs≤d by exact_mod_cast hh)
    _=_:=by simp
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeLiftedRelativeDistance432
