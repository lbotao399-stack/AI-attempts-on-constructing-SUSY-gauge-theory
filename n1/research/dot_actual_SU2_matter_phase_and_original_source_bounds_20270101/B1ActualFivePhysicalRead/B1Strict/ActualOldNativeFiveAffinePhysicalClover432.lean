import ActualOldNativeFiveAffinePhysicalFaces432
/-! Literal physical four-face clover and centered first difference
for Five, at a guarded finite lifted box. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeAdditiveAxialCurl851
noncomputable section
variable {n:ℕ}[NeZero n]
theorem fiveLiftSiteRetreat432(x:Site n)(z:LiftVector)(j:Fin 4):
    fiveLiftSite432 x (z-fiveLiftIntegerStep432 j)=retreat (fiveLiftSite432 x z) j:=by
  have h:=fiveLiftSiteAdvance432 x (z-fiveLiftIntegerStep432 j) j
  rw [sub_add_cancel] at h
  rw [h,retreat_advance]
theorem fiveLiftRealRetreat432(z:LiftVector)(j:Fin 4):
    fiveLiftReal432 (z-fiveLiftIntegerStep432 j)=fiveLiftReal432 z-actualFiveLiftStep432 j:=by
  funext k
  by_cases h:k=j <;> simp [fiveLiftReal432,fiveLiftIntegerStep432,actualFiveLiftStep432,Pi.sub_apply,h,Int.cast_sub]
theorem fiveLiftBoundAdvance432(P:ℕ)(z:LiftVector)(j:Fin 4)(hz:fiveLiftBound432 P z):
    fiveLiftBound432 (P+1) (z+fiveLiftIntegerStep432 j):=by
  intro k
  have hh:=abs_le.mp (hz k)
  rw [Pi.add_apply,fiveLiftIntegerStep432,abs_le]
  split <;> push_cast <;> constructor <;> omega
theorem fiveLiftBoundRetreat432(P:ℕ)(z:LiftVector)(j:Fin 4)(hz:fiveLiftBound432 P z):
    fiveLiftBound432 (P+1) (z-fiveLiftIntegerStep432 j):=by
  intro k
  have hh:=abs_le.mp (hz k)
  rw [Pi.sub_apply,fiveLiftIntegerStep432,abs_le]
  split <;> push_cast <;> constructor <;> omega
theorem fiveLiftBoundMono432(P Q:ℕ)(z:LiftVector)(h:P≤Q)(hz:fiveLiftBound432 P z):
    fiveLiftBound432 Q z:=fun j=>(hz j).trans (by exact_mod_cast h)
def fivePhysicalClover432(A:Link n→ℝ)(y:Site n)(μ ν:Fin 4):ℝ:=
    (1/4:ℝ)*(curl A y μ ν+curl A (retreat y μ) μ ν+
      curl A (retreat y ν) μ ν+curl A (retreat (retreat y μ) ν) μ ν)
theorem fivePhysicalCloverEq432(x:Site n)(P:ℕ)(hn:2*(P+3)<n)
    (B:FiveConstantCurv432)(T:FiveAffineCurv432)
    (hB:∀i j,B i j= -B j i)(hT:∀s i j,T s i j= -T s j i)
    (hclosed:∀i j k,T i j k+T j k i+T k i j=0)
    (z:LiftVector)(hz:fiveLiftBound432 P z)(μ ν:Fin 4):
    fivePhysicalClover432 (fiveLiftPhysicalPotential432 x (P+3) B T) (fiveLiftSite432 x z) μ ν=
      B μ ν+∑σ,fiveLiftReal432 z σ*T σ μ ν:=by
  let A:=fiveLiftPhysicalPotential432 x (P+3) B T
  have hf(Q:ℕ)(w:LiftVector)(hw:fiveLiftBound432 Q w)(hq:Q+1≤P+3):
      curl A (fiveLiftSite432 x w) μ ν=
        actualFiveAffineRadialFace432 B T (fiveLiftReal432 w) μ ν:=
    fiveLiftPhysicalFace432 x (P+3) hn B T w μ ν
      (fiveLiftBoundMono432 Q (P+3) w (by omega) hw)
      (fiveLiftBoundMono432 (Q+1) (P+3) _ hq (fiveLiftBoundAdvance432 Q w μ hw))
      (fiveLiftBoundMono432 (Q+1) (P+3) _ hq (fiveLiftBoundAdvance432 Q w ν hw))
  have hμ:=fiveLiftBoundRetreat432 P z μ hz
  have hν:=fiveLiftBoundRetreat432 P z ν hz
  have hμν:=fiveLiftBoundRetreat432 (P+1) _ ν hμ
  unfold fivePhysicalClover432
  change (1/4:ℝ)*(curl A _ μ ν+curl A _ μ ν+curl A _ μ ν+curl A _ μ ν)=_
  rw [←fiveLiftSiteRetreat432 x z μ,←fiveLiftSiteRetreat432 x z ν,
    ←fiveLiftSiteRetreat432 x (z-fiveLiftIntegerStep432 μ) ν,
    hf P z hz (by omega),hf (P+1) _ hμ (by omega),hf (P+1) _ hν (by omega),
    hf (P+1+1) _ hμν (by omega)]
  simp_rw [fiveLiftRealRetreat432]
  exact actualFiveAffineRadialCloverEq432 B T hB hT hclosed _ μ ν
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.fivePhysicalCloverEq432
