import ActualNativePhysicalStrongBareProjection432
import ActualNativeBareProjectionEvaluatedBudget432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators Matrix ENNReal Matrix.Norms.L2Operator Topology
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local notation "X" => (Link n×Fin 3→ℝ)
local notation "Uexp" => (fun (v:X) (e:Link n)=>actualFrameExpGroup (fun c=>v (e,c)))

def actualNativePhysicalBareProjectionReferenceField432(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ):
    ActualNativePathField432 (actualOldNativeBareInitialCutColorProjectionBank432 cut (Uexp 0) rm 1 a) X:=
  actualNativeBareProjectionField432 (actualOldNativeBareDirectHShape432 cut rm a)
    (actualOldNativeBareDirectDShape432 cut rm a) (actualOldNativeBareDirectTShape432 cut rm a)
    (actualOldNativeBareDirectHField432 cut rm a) (actualOldNativeBareDirectDField432 cut rm a) (actualOldNativeBareDirectTField432 cut rm a)
    actualOldNativeBareBlockLength432

theorem actualNativePhysicalBareProjectionReferenceFieldAt432(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ)(x:X):
    actualNativePathFieldAt432 (actualOldNativeBareInitialCutColorProjectionBank432 cut (Uexp 0) rm 1 a)
      (actualNativePhysicalBareProjectionReferenceField432 cut rm a) x=
      actualOldNativeBareInitialCutColorProjectionBank432 cut (Uexp x) rm 1 a:=by
  change actualNativePathFieldAt432 (actualNativeBareProjectionPath432
    (actualOldNativeBareDirectHShape432 cut rm a) (actualOldNativeBareDirectDShape432 cut rm a) (actualOldNativeBareDirectTShape432 cut rm a)
    actualOldNativeBareBlockLength432) (actualNativePhysicalBareProjectionReferenceField432 cut rm a) x=_
  unfold actualNativePhysicalBareProjectionReferenceField432
  rw [actualNativeBareProjectionFieldAt432]
  rfl

theorem actualNativePhysicalBareProjectionStrongFieldBeforePeriod432:
    ∃R a0:ℝ,0<R∧0<a0∧∃h0 h1 h2 t0 t1 t2 d1 d2:ℝ≥0∞,
      h0<∞∧h1<∞∧h2<∞∧t0<∞∧t1<∞∧t2<∞∧d1<∞∧d2<∞∧
      ∀{n m:ℕ}[NeZero n][NeZero m]{Read:Type}(cut:NativeSite n)(rm:Link n→List Read)(a ν:ℝ),0≤a→0≤ν→a+ν≤a0→
      ∀(L:ℕ)(hL:0<L)(hn:n=L*m)(s:Read→NativeSite m)(hs:∀e r,r∈rm e→s r=nativeCenteredParent (m:=m) L e.1),
      let P0:=actualOldNativeBareInitialCutColorProjectionBank432 cut (fun e=>actualFrameExpGroup (fun c=>(0:Link n×Fin 3→ℝ) (e,c))) rm 1 a
      let R0:=actualNativePhysicalBareProjectionStrongReach432 cut (fun e=>actualFrameExpGroup (fun c=>(0:Link n×Fin 3→ℝ) (e,c))) rm a L hL hn s hs
      let b0:=actualNativeBareProjectionJetBudgetValues432 h0 h1 h2 d1 d2 t0 t1 t2 actualOldNativeBareBlockLength432
      ∃P:ActualNativeCommonPathJetEnvelope432 P0,
      ActualNativeCommonFieldJetBound432 P0 (actualNativePhysicalBareProjectionReferenceField432 cut rm a) P {v|‖v‖<R} ∧
      ActualNativePhysicalStrongJetBudget432 R0 P ν b0:=by
  obtain ⟨R,a0,hR,ha0,h0,h1,h2,t0,t1,t2,d1,d2,hh0,hh1,hh2,ht0,ht1,ht2,hd1,hd2,hAll⟩:=actualOldNativeBareDirectHTDUniform432
  refine ⟨R,a0,hR,ha0,h0,h1,h2,t0,t1,t2,d1,d2,hh0,hh1,hh2,ht0,ht1,ht2,hd1,hd2,?_⟩
  intro n m _ _ Read cut rm a ν ha hν hrate L hL hn s hs
  obtain ⟨B⟩:=hAll cut rm (a+ν) (by positivity) hrate
  let V0:Config n:=fun e=>actualFrameExpGroup (fun c=>(0:Link n×Fin 3→ℝ) (e,c))
  let k:=actualOldNativeBareBlockLength432
  let H:=actualOldNativeBareDirectHShape432 cut rm a
  let D:=actualOldNativeBareDirectDShape432 cut rm a
  let T:=actualOldNativeBareDirectTShape432 cut rm a
  let PH:=actualNativePhysicalBareBlockEnvelopeRetag432 (actualOldNativeBareCutH432 cut V0) 1 rm a ν B.H
  let PD:=actualNativePhysicalBareBlockEnvelopeRetag432 (actualOldNativeBareCutCappedPower432 cut V0 k) (2*k) rm a ν B.D
  let PT:=actualNativePhysicalBareBlockEnvelopeRetag432 (actualOldNativeBareCutSlack432 cut V0) 2 rm a ν B.T
  let FH:=actualOldNativeBareDirectHField432 cut rm a
  let FD:=actualOldNativeBareDirectDField432 cut rm a
  let FT:=actualOldNativeBareDirectTField432 cut rm a
  have hFH:ActualNativeCommonFieldJetBound432 H FH PH {v|‖v‖<R}:=⟨B.Hfield.smooth,B.Hfield.value,B.Hfield.first,B.Hfield.second⟩
  have hFD:ActualNativeCommonFieldJetBound432 D FD PD {v|‖v‖<R}:=⟨B.Dfield.smooth,B.Dfield.value,B.Dfield.first,B.Dfield.second⟩
  have hFT:ActualNativeCommonFieldJetBound432 T FT PT {v|‖v‖<R}:=⟨B.Tfield.smooth,B.Tfield.value,B.Tfield.first,B.Tfield.second⟩
  have hH:=actualNativePhysicalBareBlockStrongFromHigher432 (actualOldNativeBareCutH432 cut) V0 1 (actualOldNativeBareCutHRange432 cut)
    rm a ν L hL hn s hs B.H (h0,h1,h2) ⟨B.H0,B.H1,B.H2⟩
  have hD:=actualNativePhysicalBareBlockStrongFromHigher432 (actualOldNativeBareCutCappedPower432 cut · k) V0 (2*k)
    (actualNativePhysicalBareCappedRange432 cut k) rm a ν L hL hn s hs B.D (1/4,d1,d2) ⟨B.D0,B.D1,B.D2⟩
  have hT:=actualNativePhysicalBareBlockStrongFromHigher432 (actualOldNativeBareCutSlack432 cut) V0 2 (actualOldNativeBareCutSlackRange432 cut)
    rm a ν L hL hn s hs B.T (t0,t1,t2) ⟨B.T0,B.T1,B.T2⟩
  let P:=actualNativeBareProjectionEnvelope432 H D T PH PD PT k
  refine ⟨P,actualNativeBareProjectionFieldBound432 H D T FH FD FT PH PD PT _ k hFH hFD hFT,?_⟩
  have hG:=actualNativePhysicalStrongBareGroupedSign432 _ _ _ _ ν d1 d2 t0 t1 t2 k hD hT
  have hAll:=ActualNativePhysicalStrongJetBudget432.scale _ _ _ _
    (ActualNativePhysicalStrongJetBudget432.add _ _ _ _ _ _ _ (ActualNativePhysicalStrongJetBudget432.one (fun i:ActualOldNativeSpinSite432 n=>nativeCenteredParent (m:=m) L i.1) s a ν)
      (ActualNativePhysicalStrongJetBudget432.scale _ _ _ _ (ActualNativePhysicalStrongJetBudget432.mul _ _ _ _ _ _ _ hH hG) (1/16:ℂ))) (1/2:ℂ)
  exact hAll
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBareProjectionReferenceFieldAt432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBareProjectionStrongFieldBeforePeriod432
