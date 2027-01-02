import ActualOldNativeDirectSignedWordExpSmooth432
import ActualOldNativeDirectExpBandCapInactiveCoherent432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
noncomputable section
variable {n:ℕ}[NeZero n]{Read:Type}
local notation "Spin" => ActualOldNativeSpinSite432 n
local notation "E" => (Link n × Fin 3 → ℝ)
local notation "Uexp" => (fun (v:E) (e:Link n) => actualFrameExpGroup (fun c=>v (e,c)))
theorem actualOldNativeDirectBandDiffSmooth432(x:Site n)(p:ActualOldNativeTwoBandPaths432)(c d:Fin 3):
    ContDiff ℝ 2 (fun v:E=>actualOldNativeBandColorDifference432 (Uexp v) x p c d):=by
  unfold actualOldNativeBandColorDifference432
  simp only [Matrix.sub_apply]
  exact ((actualOldNativeDirectAdjointWordExpSmooth432 x (actualOldNativeBandJoinedRoute432 p) c d).of_le (by simp)).sub
    ((actualOldNativeDirectAdjointWordExpSmooth432 x (actualOldNativeBandComparisonRoute432 p) c d).of_le (by simp))
theorem actualOldNativeDirectBandCappedSmooth432(x:Site n)(p:ActualOldNativeTwoBandPaths432)
    (η K:ℝ)(c d:Fin 3):
    ContDiff ℝ 2 (fun v:E=>actualOldNativeBandCappedDifference432 (Uexp v) x η K p c d):=by
  let A:=fun v:E=>actualOldNativeBandColorDifference432 (Uexp v) x p
  have hA(c d):ContDiff ℝ 2 (fun v=>A v c d):=actualOldNativeDirectBandDiffSmooth432 x p c d
  have hHS:ContDiff ℝ 2 (fun v=>actualOldNativeBandColorHSsq432 (A v)):=by
    unfold actualOldNativeBandColorHSsq432
    apply ContDiff.sum
    intro i _
    apply ContDiff.sum
    intro j _
    simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    have hr:=Complex.reCLM.contDiff.comp (hA i j)
    have hi:=Complex.imCLM.contDiff.comp (hA i j)
    exact (hr.mul hr).add (hi.mul hi)
  have hh:ContDiff ℝ 2 (fun v:E=>(4-actualOldNativeBandColorHSsq432 (A v)/
    actualOldNativeBandDifferenceScale432 η K p)/3):=(contDiff_const.sub (hHS.div_const _)).div_const _
  unfold actualOldNativeBandCappedDifference432 actualOldNativeBareBlockProfile432
  simp only [Matrix.smul_apply,smul_eq_mul]
  exact (Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp hh)).mul (hA c d)
theorem actualOldNativeDirectBandTransportCoeffSmooth432
    (F:LiftVector→Fin 4→Fin 4→ℂ)(cut:NativeSite n)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (i j:Spin)(p:ActualOldNativeBandPath432)(c d:Fin 3):
    ContDiff ℝ 2 (fun v:E=>(actualOldNativeBandTransport432 F (Uexp v) cut rm stride a).coeff i j p c d):=by
  unfold actualOldNativeBandTransport432
  dsimp only
  by_cases h:endSigned i.1 (actualOldNativeBandRoute432 p)=j.1
  · simp only [if_pos h,Matrix.smul_apply,smul_eq_mul]
    exact contDiff_const.mul ((actualOldNativeDirectAdjointWordExpSmooth432 i.1 (actualOldNativeBandRoute432 p) c d).of_le (by simp))
  · simp only [if_neg h,Matrix.zero_apply];exact contDiff_const
theorem actualOldNativeDirectBandErrorCoeffSmooth432
    (F:LiftVector→Fin 4→Fin 4→ℂ)(cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (i j:Spin)(p:ActualOldNativeTwoBandPaths432×Fin 4)(c d:Fin 3):
    ContDiff ℝ 2 (fun v:E=>(actualOldNativeBandError432 F (Uexp v) cut η K rm stride a).coeff i j p c d):=by
  unfold actualOldNativeBandError432
  dsimp only
  by_cases h:endSigned i.1 (actualOldNativeBandJoinedRoute432 p.1)=j.1
  · simp only [if_pos h,Matrix.smul_apply,smul_eq_mul]
    exact contDiff_const.mul (actualOldNativeDirectBandCappedSmooth432 i.1 p.1 η K c d)
  · simp only [if_neg h,Matrix.zero_apply];exact contDiff_const
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectBandTransportCoeffSmooth432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectBandErrorCoeffSmooth432
