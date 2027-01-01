import ActualOldNativeLiteralT0HeldStageNumericsEventually432
import ActualOldNativeC3ScheduledRowChoice432
import ActualOldNativeAffectedScaleAbsorption432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeInverseShell851 XuGap.ActualNativePathJetPrice851
open Filter Topology
noncomputable section
variable {step:ActualOrdinaryHistoryStep}
local notation "IT0"=>ActualOldNativeT0Label432 step.L step.J
local notation "P"=>actualOldNativeT0Radius432 step.L step.J
variable (J:ℕ)(κmin Dcost:ℝ)(hmin:0<κmin)
local notation "row"=>actualOldNativeC3CompleteScheduledRow432 J step.J κmin Dcost
local notation "hcd"=>actualOldNativeC3ScheduledFineCdPositive432 J step.J κmin Dcost hmin
theorem actualOldNativeLiteralT0C3ScaleEventually432
    (ε δF δQ lam ρ:ℝ)
    (hε:0<ε)(hκ:0<step.κ)(hL2:2≤step.L)
    (hF:0<δF)(hFs:δF≤actualOldNativeRawBorelUniformThreshold432)(hQ:0<δQ)(hδQ:δQ≤1)
    (hρ:0<ρ)(r:ℝ→ℝ)(c:ℝ)(hc:0<c)
    (hr:∀ᶠ x in 𝓝[>] (0:ℝ),c*(Real.log (x^(-2:ℝ)))^2≤r x)
    (t aF aN:ℝ→ℝ)(Ct:ℝ)(hCt:0≤Ct)
    (ht:∀ᶠ x in 𝓝[>] (0:ℝ),0≤t x∧t x≤Ct*x*Real.exp ((Real.log (Real.log (x^(-2:ℝ))))^2))
    (haF:∀ᶠ x in 𝓝[>] (0:ℝ),0<aF x∧aF x≤t x)
    (haN:∀ᶠ x in 𝓝[>] (0:ℝ),0<aN x∧aN x≤t x):
    let A0:=Classical.choose (actualOldNativeCanonicalSectorScalarThreshold432 (step:=step) (I:=IT0)
      row P (actualOldNativeCanonicalSectorStageD432 step.L P) (actualOldNativeCanonicalSectorStageK432 step.L P)
      ε δF δQ hε hcd hκ hL2 hF hFs hQ hδQ)
    let rGeom:=Classical.choose (actualOldNativeCanonicalSectorStageGeometry432 step.L P step.hL).2.2.2.2
    let rLarge:=
      let BQ:=3*(5*((step.L+8*P:ℕ):ℝ)+ε)
      let E:=(3*(Fintype.card HistTwo:ℝ)*actualOldHistUniformEllCap432 J κmin row)*
        actualOldNativeLiftGeom432 (actualOldHistUniformContourWidth432 J κmin row/4)*Real.exp lam
      let RF:=(4:ℝ)/(step.L:ℝ)+2
      let RQ:=((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)+2
      let F0:=12*Real.exp (lam*RF)
      let N0:=3*BQ*Real.exp (lam*RQ)
      let Kmat:=Real.sqrt (1/384:ℝ)*(Real.sqrt (ActualOrdinaryRowConstants.cdfine row)*F0+E*F0+Real.sqrt step.κ*N0)
      let B:=Kmat*(384*(36*(step.L:ℝ)^4+12))*nativeShellConstant (lam-ρ)
      let m:=actualOldNativeUniformFloorLambda432 step.L (5*step.L+12*P) (ActualOrdinaryRowConstants.cdfine row) step.κ
      let Bw:ℝ:=B^2+1
      let hm:0<m:=(actualOldNativeSelectedFloorUniformConstants432 step.L (5*step.L+12*P) (ActualOrdinaryRowConstants.cdfine row) step.κ hcd hκ).1
      let hm1:m≤1:=(actualOldNativeSelectedFloorUniformConstants432 step.L (5*step.L+12*P) (ActualOrdinaryRowConstants.cdfine row) step.κ hcd hκ).2.1
      let hB:0≤Bw:=by dsimp [Bw];positivity
      Classical.choose (actualOldNativeCanonicalCovarianceLargeWindowRadius432 step.L m ρ Bw hm hm1 hρ hB)
    ∀ᶠ x in 𝓝[>] (0:ℝ),0≤x^((49:ℝ)/50)∧x^((49:ℝ)/50)<A0∧rGeom≤r x∧rLarge≤r x∧
      0<aF x∧0<aN x∧2*aF x≤x^((49:ℝ)/50)∧2*aN x≤x^((49:ℝ)/50) :=by
  intro A0 rGeom rLarge
  have hnum:=actualOldNativeLiteralT0HeldStageNumericsEventually432 (step:=step) row J κmin ε δF δQ lam ρ
    hε hcd hκ hL2 hF hFs hQ hδQ hρ r c hc hr
  have hRatio0:=actualOldNativeAffectedScaleAbsorption432 (fun _=>0) t (fun _=>0) 0 Ct (1/24)
    (by norm_num) hCt (by norm_num) (Filter.Eventually.of_forall (fun _=>by simp)) ht
    (Filter.Eventually.of_forall (fun _=>by simp))
  have hRatio:Tendsto (fun x:ℝ=>t x/x^((49:ℝ)/50)) (𝓝[>] 0) (𝓝 0):=by simpa using hRatio0
  have hSmall:∀ᶠ x in 𝓝[>] (0:ℝ),t x/x^((49:ℝ)/50)<(1:ℝ)/2:=
    hRatio.eventually (eventually_lt_nhds (by norm_num))
  filter_upwards [hnum,hSmall,haF,haN,self_mem_nhdsWithin] with x hn hs hf hnn hx
  have hA:0<x^((49:ℝ)/50):=Real.rpow_pos_of_pos hx _
  have ht':t x<(1:ℝ)/2*x^((49:ℝ)/50):=(div_lt_iff₀ hA).1 hs
  exact ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2,hf.1,hnn.1,by linarith only [hf.2,ht'],
    by linarith only [hnn.2,ht']⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0C3ScaleEventually432
