import Step05ActualNativeP2ActualFamily432
import Step05ActualNativeP2ActualFineRowLocal432
import Step05ActualNativeSignedLinearBasisLiftRead432
import Step05ActualNativeLinearPolarRow432
import Step05ActualNativeFinePhysicalPeriodReindex432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators Topology
open Filter
set_option maxHeartbeats 3000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeExpandFine432 step n
local notation "MC" n=>rawTopNativeExpandCoarse432 n
local instance p2FineLimitN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance p2FineLimitM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance p2FineLimitDecEq(n:ℕ):DecidableEq (RawTopNativeJointExpand432 step n):=Classical.decEq _
local instance p2FineLimitDraw:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (D:∀n:ℕ,RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)
variable (δF δQ Cn rad:ℝ)
variable (a:∀n:ℕ,Site (MC n).val→TagA)(b:∀n:ℕ,Link (MC n).val→TagB)
variable (hδQ:δQ≤1)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:LiftVector)
variable (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
local notation "C"=>rawTopNativeP2ExpansionMatrix432 step D δF δQ Cn rad a b hδQ steps row cut hcap
local notation "center"=>rawTopNativeP2ExpansionCenterLift432 step
local notation "cutF"=>rawTopNativeP2ExpansionCut432 step cut
local notation "centerF"=>rawTopNativeP2ExpansionCenter432 step

theorem rawTopNativeP2ActualFineRowExpandingCauchy432(J:ℕ)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (x y:LiftVector)(h:RawTopOrdinarySignedChannel432)(r:MidResidue step.L)
    (f:HistTwo)(c:Fin 3)(role:Bool)(s:RawTopBlochSlot432 step.L)(d:Fin 3):
    CauchySeq (rawTopNativeP2RowJointExpandEntry432 step cutF centerF C x y (.inl (h,r,f,c,role)) s d):=by
  classical
  let z:=rawTopNativeSignedLiftInverseSite432 cut center h (rawTopNativeGaugeLiftedCellCoord432 step.L x r)
  cases s with
  | inr s=>
    cases s
    have he(n:ℕ):rawTopNativeP2RowJointExpandEntry432 step cutF centerF C x y (.inl (h,r,f,c,role)) (.inr ()) d n=0:=by
      unfold rawTopNativeP2RowJointExpandEntry432 rawTopNativeP2ExpansionCenter432 rawTopNativeP2ExpansionCut432
      rw [rawTopNativeP2RowLiftedFine432 step n cut center x h r f c role,rawTopNativeJointExpandFrameCellLift432]
      unfold rawTopNativeP2ExpansionMatrix432
      exact rawTopNativeActualP2FrameFineRowZero432 (hNM:=rfl) (D n).T (D n).aD (D n).mD (D n).dD δF δQ Cn rad (a n) (b n) hδQ
        steps row (cutF n) hcap h _ role _
    have hfun:rawTopNativeP2RowJointExpandEntry432 step cutF centerF C x y (.inl (h,r,f,c,role)) (.inr ()) d=(fun _:ℕ=>0):=funext he
    rw [hfun]
    exact cauchySeq_const 0
  | inl s=>
    rcases s with ⟨s,j⟩
    let q:RawTopNativeLiftedJetSlot432:=((rawTopNativeGaugeLiftedCellCoord432 step.L y s,j),d)
    let v:=rawTopNativeSignedLiftInverseSlot432 cut center h q
    let σ:ℝ:=if h.2 v.1.2 then 1 else -1
    cases role
    · let A:=Real.sqrt (row.cdfine/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))
      let F:=fun N:ℕ+=>letI:NeZero N.val:=⟨N.ne_zero⟩
        rawTopNativeFineFRowTensor432 1 f c (rawTopNativePeriodizeLiftSite432 (n:=N.val) z) (fun _=>rawTopNativePeriodizeLiftJet432 (n:=N.val) v)
      have hF:=rawTopNativeFinePhysicalPeriodReindex432 step F (rawTopNativeFineFRowPhysicalCauchy432 f c z (fun _:Fin 1=>v))
      have he(n:ℕ):rawTopNativeP2RowJointExpandEntry432 step cutF centerF C x y (.inl (h,r,f,c,false)) (.inl (s,j)) d n=A*(σ*F (NF n)):=by
        unfold rawTopNativeP2RowJointExpandEntry432 rawTopNativeP2ExpansionCenter432 rawTopNativeP2ExpansionCut432
        rw [rawTopNativeP2RowLiftedFine432 step n cut center x h r f c false,rawTopNativeJointExpandFineCellLift432]
        unfold rawTopNativeP2ExpansionMatrix432
        exact rawTopNativeActualP2FineFRowLiftedRead432 (hNM:=rfl) (D n).T (D n).aD (D n).mD (D n).dD
          δF δQ Cn rad (a n) (b n) hδQ steps row cut hcap
          h (rawTopNativePeriodizeLiftSite432 (n:=(NF n).val) z,f,c) q
      rw [funext he]
      exact rawTopNativeRealCauchyMul432 _ _ (rawTopNativeRealCauchyConst432 A) (rawTopNativeRealCauchyMul432 _ _ (rawTopNativeRealCauchyConst432 σ) hF)
    · let A:=Real.sqrt (1/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))
      let F:=fun N:ℕ+=>letI:NeZero N.val:=⟨N.ne_zero⟩
        rawTopNativeFineERowTensor432 1 steps row f c (rawTopNativePeriodizeLiftSite432 (n:=N.val) z) (fun _=>rawTopNativePeriodizeLiftJet432 (n:=N.val) v)
      have hF:=rawTopNativeFinePhysicalPeriodReindex432 step F (rawTopNativeFineERowPhysicalLimit432 J steps hA hJ κmin hmin hκ row hRow f c z (fun _:Fin 1=>v))
      have he(n:ℕ):rawTopNativeP2RowJointExpandEntry432 step cutF centerF C x y (.inl (h,r,f,c,true)) (.inl (s,j)) d n=A*(σ*F (NF n)):=by
        unfold rawTopNativeP2RowJointExpandEntry432 rawTopNativeP2ExpansionCenter432 rawTopNativeP2ExpansionCut432
        rw [rawTopNativeP2RowLiftedFine432 step n cut center x h r f c true,rawTopNativeJointExpandFineCellLift432]
        unfold rawTopNativeP2ExpansionMatrix432
        exact rawTopNativeActualP2FineERowLiftedRead432 (hNM:=rfl) (D n).T (D n).aD (D n).mD (D n).dD
          δF δQ Cn rad (a n) (b n) hδQ J steps hA hJ κmin hmin hκ row hRow cut hcap
          h (rawTopNativePeriodizeLiftSite432 (n:=(NF n).val) z,f,c) q
      rw [funext he]
      exact rawTopNativeRealCauchyMul432 _ _ (rawTopNativeRealCauchyConst432 A) (rawTopNativeRealCauchyMul432 _ _ (rawTopNativeRealCauchyConst432 σ) hF)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeP2ActualFineRowExpandingCauchy432
