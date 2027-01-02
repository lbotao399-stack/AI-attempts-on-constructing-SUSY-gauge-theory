import ActualOldNativeBareDirectHTDData432
import ActualOldNativeBareHTDCommonPhysicalFields432
import ActualOldNativeBareCommonCappedQuarter432
import ActualOldNativeBareFixedRadiusBeforePeriodBudget432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix Matrix.Norms.L2Operator ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
theorem actualOldNativeBareDirectHTDUniform432:
    ∃R a0:ℝ,0<R∧0<a0∧∃h0 h1 h2 t0 t1 t2 d1 d2:ℝ≥0∞,
      h0<∞∧h1<∞∧h2<∞∧t0<∞∧t1<∞∧t2<∞∧d1<∞∧d2<∞∧
      ∀{n:ℕ}[NeZero n]{Read:Type}(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ),0≤a→a≤a0→
      Nonempty (ActualOldNativeBareDirectHTDData432 cut rm a R h0 h1 h2 t0 t1 t2 d1 d2):=by
  obtain ⟨R,hR,hCap⟩:=actualOldNativeDirectAPWeakSlackCap432
  obtain ⟨B,C,hB,hC,hFrame⟩:=actualOldNativeDirectFrameJetCap432 R
  obtain ⟨a0,ha0,hQuarter⟩:=actualOldNativeBareCommonCappedQuarter432
  let K:=3*(4*(B+C+B^2))
  let D:=actualOldNativeSpinFiniteMass432 gradingSpin*(4*(K+actualOldNativeBareGammaMass432*K))
  let M:=actualOldNativeBareHMass432
  let T:=actualOldNativeBareTMass432
  let t1:=2*M*D/256
  let t2:=(2*M*D+2*D^2)/256
  let Q:=1+T+t1+t2
  let k:=actualOldNativeBareBlockLength432
  let d0:=8*actualOldNativeBareBlockRho432^k
  let d1:=(k:ℝ)*Q^k
  let d2:=(k:ℝ)^2*Q^k
  let W:=fun (r:ℕ)(p:ℝ)=>ENNReal.ofReal (Real.exp (a0*(1:ℝ)*(32*(2*r+5:ℕ)^4:ℝ))*(12*((2*r+1:ℕ):ℝ)^4*p))
  have hFin(r:ℕ)(p:ℝ):W r p<∞:=ENNReal.ofReal_lt_top
  refine ⟨R,a0,hR,ha0,W 1 M,W 1 D,W 1 D,W 2 T,W 2 t1,W 2 t2,W (2*k) d1,W (2*k) d2,
    hFin _ _,hFin _ _,hFin _ _,hFin _ _,hFin _ _,hFin _ _,hFin _ _,hFin _ _,?_⟩
  intro n hn Read cut rm a ha ha'
  obtain ⟨hM,hD,hT,ht1,ht2,hd0,hd1,hd2,hfH,hfT,hfD⟩:=
    actualOldNativeBareHTDCommonPhysicalFields432 R B C hB hC hFrame
      (fun v hv cut k=>(hCap v hv cut).2 k) cut rm a k
  let U0:Config n:=fun e=>actualFrameExpGroup (fun c=>(0:Link n×Fin 3→ℝ) (e,c))
  let A:=actualOldNativeBareCutH432 cut U0
  let S:=actualOldNativeBareCutSlack432 cut U0
  let P:=actualOldNativeBareCutCappedPower432 cut U0 k
  refine ⟨⟨actualOldNativeBareFixedRadiusEnvelope432 A 1 rm 1 a M D D hM hD hD,
    actualOldNativeBareFixedRadiusEnvelope432 S 2 rm 1 a T t1 t2 hT ht1 ht2,
    actualOldNativeBareFixedRadiusEnvelope432 P (2*k) rm 1 a d0 d1 d2 hd0 hd1 hd2,hfH,hfT,hfD,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simpa only [W,actualOldNativeBareDirectHShape432,actualOldNativeBareFixedRadiusEnvelope432,A,U0,Nat.cast_one] using actualOldNativeBareFixedRadiusBeforePeriodBudget432 A 1 rm 1 a a0 M ha' hM
  · simpa only [W,actualOldNativeBareDirectHShape432,actualOldNativeBareFixedRadiusEnvelope432,A,U0,Nat.cast_one] using actualOldNativeBareFixedRadiusBeforePeriodBudget432 A 1 rm 1 a a0 D ha' hD
  · simpa only [W,actualOldNativeBareDirectHShape432,actualOldNativeBareFixedRadiusEnvelope432,A,U0,Nat.cast_one] using actualOldNativeBareFixedRadiusBeforePeriodBudget432 A 1 rm 1 a a0 D ha' hD
  · simpa only [W,actualOldNativeBareDirectTShape432,actualOldNativeBareFixedRadiusEnvelope432,S,U0,Nat.cast_one] using actualOldNativeBareFixedRadiusBeforePeriodBudget432 S 2 rm 1 a a0 T ha' hT
  · simpa only [W,actualOldNativeBareDirectTShape432,actualOldNativeBareFixedRadiusEnvelope432,S,U0,Nat.cast_one] using actualOldNativeBareFixedRadiusBeforePeriodBudget432 S 2 rm 1 a a0 t1 ha' ht1
  · simpa only [W,actualOldNativeBareDirectTShape432,actualOldNativeBareFixedRadiusEnvelope432,S,U0,Nat.cast_one] using actualOldNativeBareFixedRadiusBeforePeriodBudget432 S 2 rm 1 a a0 t2 ha' ht2
  · exact hQuarter P rm a ha ha'
  · simpa only [W,actualOldNativeBareDirectDShape432,actualOldNativeBareFixedRadiusEnvelope432,P,U0,k,Nat.cast_one] using actualOldNativeBareFixedRadiusBeforePeriodBudget432 P (2*k) rm 1 a a0 d1 ha' hd1
  · simpa only [W,actualOldNativeBareDirectDShape432,actualOldNativeBareFixedRadiusEnvelope432,P,U0,k,Nat.cast_one] using actualOldNativeBareFixedRadiusBeforePeriodBudget432 P (2*k) rm 1 a a0 d2 ha' hd2
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareDirectHTDUniform432
