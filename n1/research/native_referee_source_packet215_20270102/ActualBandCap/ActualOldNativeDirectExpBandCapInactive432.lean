import ActualOldNativeFirstW1CoarseBandPureWeak432
import ActualFrameExpScalarAndChord432

/-! On the same direct old exponentiated physical field near flat,
the original coarse band cap is inactive simultaneously for every
actual countable path label. This supplies actual smooth germ input,
not an independent truncation or a gauge fit. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeAdjointPathLipschitz851
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 300000
variable {n:ℕ}[NeZero n]
theorem actualOldNativeBandOrderLength432(o:FrameOrder)(v:LiftVector):
    (actualOrderedLiftRoute o v).length=∑i:Fin 4,(v i).natAbs:=by
  calc
    _=∑i:Fin 4,(v (o i)).natAbs:=by simp [actualOrderedLiftRoute,axisRoute,Fin.sum_univ_four,Nat.add_assoc]
    _=_:=Equiv.sum_comp o (fun i=>(v i).natAbs)
theorem actualOldNativeBandComparisonLength432(p:ActualOldNativeTwoBandPaths432):
    (actualOldNativeBandComparisonRoute432 p).length≤(actualOldNativeBandJoinedRoute432 p).length:=by
  unfold actualOldNativeBandComparisonRoute432 actualOldNativeBandTotalLift432
    actualOldNativeBandJoinedRoute432 actualOldNativeBandRoute432
  rw [canonicalRoute_length,List.length_append,actualOldNativeBandOrderLength432,actualOldNativeBandOrderLength432,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _=>Int.natAbs_add_le _ _)

theorem actualOldNativeDirectBandDifferenceEntry432(U:Config n)(x:Site n)(p:ActualOldNativeTwoBandPaths432)(δ:ℝ)
    (hδ:0≤δ)(h:∀e:Link n,chord (U e)≤δ)(c d:Fin 3):
    ‖actualOldNativeBandColorDifference432 U x p c d‖≤4*δ*(actualOldNativeBandJoinedRoute432 p).length:=by
  let V:Config n:=fun _=>1
  have ha:=actualOldNativeLocalRouteAdjointDifference432 U V x (actualOldNativeBandJoinedRoute432 p) δ
    (fun e _=>by simpa [V] using h e) c d
  have hb:=actualOldNativeLocalRouteAdjointDifference432 U V x (actualOldNativeBandComparisonRoute432 p) δ
    (fun e _=>by simpa [V] using h e) c d
  rw [show signedTransport V x (actualOldNativeBandJoinedRoute432 p)=1 from actualOldNativeIdentityTransport432 x _] at ha
  rw [show signedTransport V x (actualOldNativeBandComparisonRoute432 p)=1 from actualOldNativeIdentityTransport432 x _] at hb
  unfold actualOldNativeBandColorDifference432
  simp only [Matrix.sub_apply]
  have hL:((actualOldNativeBandComparisonRoute432 p).length:ℝ)≤(actualOldNativeBandJoinedRoute432 p).length:=by
    exact_mod_cast actualOldNativeBandComparisonLength432 p
  calc
    _ ≤ ‖actualOldNativeAdjointBlock432 (signedTransport U x (actualOldNativeBandJoinedRoute432 p)) c d-
      actualOldNativeAdjointBlock432 1 c d‖+
      ‖actualOldNativeAdjointBlock432 (signedTransport U x (actualOldNativeBandComparisonRoute432 p)) c d-
        actualOldNativeAdjointBlock432 1 c d‖:=by
      let A:=actualOldNativeAdjointBlock432 (signedTransport U x (actualOldNativeBandJoinedRoute432 p)) c d
      let B:=actualOldNativeAdjointBlock432 (signedTransport U x (actualOldNativeBandComparisonRoute432 p)) c d
      let C:=actualOldNativeAdjointBlock432 1 c d
      change ‖A-B‖≤‖A-C‖+‖B-C‖
      rw [show A-B=(A-C)+(C-B) by ring,norm_sub_rev B C]
      exact norm_add_le _ _
    _≤_:=by
      have hb':2*δ*((actualOldNativeBandComparisonRoute432 p).length:ℝ)≤2*δ*(actualOldNativeBandJoinedRoute432 p).length:=
        mul_le_mul_of_nonneg_left hL (by positivity)
      linarith [ha,hb]

theorem actualOldNativeDirectBandCapInactive432(U:Config n)(x:Site n)(p:ActualOldNativeTwoBandPaths432)
    (η K δ:ℝ)(hη:0<η)(hK:0<K)(hδ:0≤δ)(hSmall:12*δ≤K*η)
    (h:∀e:Link n,chord (U e)≤δ):
    actualOldNativeBandCappedDifference432 U x η K p=actualOldNativeBandColorDifference432 U x p:=by
  let l:ℝ:=(actualOldNativeBandJoinedRoute432 p).length
  have hl:0≤l:=by dsimp [l];positivity
  have hscale:0<actualOldNativeBandDifferenceScale432 η K p:=by
    unfold actualOldNativeBandDifferenceScale432
    positivity
  apply actualOldNativeBandCappedDifferenceExact432 U x η K p hscale
  unfold actualOldNativeBandColorHSsq432 actualOldNativeBandDifferenceScale432
  have hEntry(c d:Fin 3):‖actualOldNativeBandColorDifference432 U x p c d‖^2≤(4*δ*l)^2:=
    pow_le_pow_left₀ (norm_nonneg _) (actualOldNativeDirectBandDifferenceEntry432 U x p δ hδ h c d) 2
  calc
    _≤∑c:Fin 3,∑d:Fin 3,(4*δ*l)^2:=by
      apply Finset.sum_le_sum
      intro c _
      exact Finset.sum_le_sum (fun d _=>hEntry c d)
    _=(12*δ*l)^2:=by simp;ring
    _≤(K*η*(1+l)^2)^2:=by
      have hm:12*δ*l≤K*η*l:=mul_le_mul_of_nonneg_right hSmall hl
      have hll:l≤(1+l)^2:=by nlinarith [sq_nonneg l]
      exact pow_le_pow_left₀ (by positivity) (hm.trans (mul_le_mul_of_nonneg_left hll (by positivity))) 2

theorem actualOldNativeDirectExpBandCapInactive432(v:Link n×Fin 3→ℝ)(x:Site n)
    (p:ActualOldNativeTwoBandPaths432)(η K:ℝ)(hη:0<η)(hK:0<K)
    (h:∀q,|v q|≤K*η/36):
    actualOldNativeBandCappedDifference432 (fun e=>actualFrameExpGroup (fun c=>v (e,c))) x η K p=
      actualOldNativeBandColorDifference432 (fun e=>actualFrameExpGroup (fun c=>v (e,c))) x p:=by
  apply actualOldNativeDirectBandCapInactive432 _ x p η K (K*η/12) hη hK (by positivity) (by linarith)
  intro e
  have hh:=actualFrameExpDisplacement (fun c=>v (e,c))
  rw [←actualFrameExpGroupMatrix,←norm_sub_rev,fundamentalChordNorm] at hh
  refine hh.trans ?_
  calc
    _≤∑c:Fin 3,K*η/36:=Finset.sum_le_sum (fun c _=>h (e,c))
    _=_:=by simp;ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectExpBandCapInactive432
