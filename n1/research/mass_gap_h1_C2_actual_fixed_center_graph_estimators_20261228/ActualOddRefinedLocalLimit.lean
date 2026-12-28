import XuGap.ActualCropPairBound
import XuGap.ActualUniformWardBox
import XuGap.ActualPairCenterCropLocalLimit
import XuGap.ActualSpatialPairLocal
noncomputable section
open MeasureTheory Real Filter Topology Set Metric
open scoped InnerProductSpace SchwartzMap
namespace XuGap
open ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (A B:Module.End ℂ S.resolution.smooth)
 (hAdj:∀ u v:S.resolution.smooth,⟪(A u:H),(v:H)⟫_ℂ=⟪(u:H),(B v:H)⟫_ℂ)
 (hA:ActualSeminormRegular S A) (hB:ActualSeminormRegular S B)
 {r:ℝ} {E:ℝ} (he:0<E)
 (hLocal:∀ d:Spatial,‖d‖≤6*r→∀ b:Bool,∀ z:ℂ,∀ x:Momentum,∀ y w:Spatial,
    6*(r+6*r)<‖w-y‖→
    Commute (oddDiff (X.fields.susy.spin z) (S.shiftCore (x+spaceVector y) (actualCenteredPairComponent X A B d b)))
      (S.shiftCore (x+spaceVector w) (actualCenteredPairComponent X A B d b))∧
    Commute (oddDiff ((X.fields.susy.spin z)*(X.fields.susy.spin z)) (S.shiftCore (x+spaceVector y) (actualCenteredPairComponent X A B d b)))
      (S.shiftCore (x+spaceVector w) (actualCenteredPairComponent X A B d b)))
 (hFar:∀ d:Spatial,‖d‖≤6*r→∀ b:Bool,∀ W:CoreField S.resolution.smooth,W∈X.fields.fields univ→∀ x:Momentum,
    ∀ᶠ n:ℕ in atTop,Commute (S.shiftCore (spaceRay n+x) (actualCenteredPairComponent X A B d b)) W.act)
 (hSpatial:∀ x y:Spatial,6*r<‖y-x‖→
    actualSpatialOdd S B x*actualSpatialOdd S A y+actualSpatialOdd S A y*actualSpatialOdd S B x=0)
include hAdj hA hB hLocal hFar hSpatial in
theorem actualOdd_refinedLocalLimit :
    ∃ C:ℝ,0≤C∧∀ a b c f {δ:ℝ},0<δ→b-a≤δ→f-c≤δ→
      ∀ (g:Spatial→ℂ),Continuous g→Integrable g→Integrable (fun x=>‖g x‖^2)→∀ v:H,
        ‖∫ y,g y • (actualSpatialOdd S A y (actualCropCore he a b c f S v):H)‖^2≤
        (‖A X.fields.vacuum‖^2+‖B X.fields.vacuum‖^2+C*√δ)*‖v‖^2*
          (volume.real (closedBall (0:Spatial) (6*r))*∫ x,‖g x‖^2):=by
  obtain ⟨C,hC,hcenter⟩:=actualPair_centerCrop_localLimit X A B hAdj hA hB he (6*r) hLocal hFar
  refine ⟨C,hC,fun a b c f δ hd hab hcf g hgc hg hg2 v=>?_⟩
  let P:=actualCropCore he a b c f S
  have hBound (F:Module.End ℂ S.resolution.smooth) (hF:ActualSeminormRegular S F):
      ∃ M:ℝ,0≤M∧∀ x:Spatial,∀ v:H,‖actualSpatialOdd S F x (P v)‖≤M*‖v‖:=by
    obtain ⟨m,K,hK,h⟩:=ActualSeminormRegular.shift_bound S hF
    obtain ⟨n,hn⟩:=exists_nat_gt (max E 0)
    have hn':0<n:=by exact_mod_cast (le_max_right E 0).trans_lt hn
    have hE:E≤n:=(le_max_left E 0).trans hn.le
    refine ⟨K*(1+(n:ℝ))^m,by positivity,fun x v=>?_⟩
    have hP:P v=originalSmoothCut S E (S.read (actualTransverseCropSymbol E he.le a b c f) v):=rfl
    rw [hP]
    exact (h (spaceVector x) _).trans ((mul_le_mul_of_nonneg_left
      ((actualSmoothCut_seminorm S hn' hE m _).trans
        (mul_le_mul_of_nonneg_left ((S.read (actualTransverseCropSymbol E he.le a b c f)).le_of_opNorm_le
          (actualTransverseCrop_contract S E he.le a b c f) v |>.trans_eq (one_mul _)) (by positivity))) hK).trans_eq (by ring))
  obtain ⟨M,hM,hMA⟩:=hBound A hA
  obtain ⟨N,hN,hNB⟩:=hBound B hB
  have hAdj' (x:Spatial) (u v:S.resolution.smooth):
      ⟪(actualSpatialOdd S A x u:H),(v:H)⟫_ℂ=⟪(u:H),(actualSpatialOdd S B x v:H)⟫_ℂ:=
    actualShiftCore_formal S A B hAdj (spaceVector x) u v
  have hContA (v:H):Continuous (fun x:Spatial=>(actualSpatialOdd S A x (P v):H)):=
    (ActualSeminormRegular.shift_cont S hA (P v)).comp spaceVector.continuous
  have hContB (v:H):Continuous (fun x:Spatial=>(actualSpatialOdd S B x (P v):H)):=
    (ActualSeminormRegular.shift_cont S hB (P v)).comp spaceVector.continuous
  have hLoc (x y:Spatial) (h:6*r<‖y-x‖):
      actualSpatialOdd S B x*actualSpatialOdd S A y+actualSpatialOdd S A y*actualSpatialOdd S B x=0:=
    hSpatial x y h
  let O:=actualGeneralOddBand (fun x=>actualSpatialOdd S A x) (fun x=>actualSpatialOdd S B x) P hAdj' hM hN hMA hNB hContA hContB hLoc
  let K:=‖A X.fields.vacuum‖^2+‖B X.fields.vacuum‖^2+C*√δ
  have hK:0≤K:=by unfold K;positivity
  have hAnti (x y:Spatial) (v:H):‖⟪O.A x v,O.A y v⟫_ℂ+⟪O.B y v,O.B x v⟫_ℂ‖≤K*‖v‖^2:=by
    by_cases h:‖y-x‖≤6*r
    · change ‖⟪(actualSpatialOdd S A x (P v):H),(actualSpatialOdd S A y (P v):H)⟫_ℂ+
        ⟪(actualSpatialOdd S B y (P v):H),(actualSpatialOdd S B x (P v):H)⟫_ℂ‖≤_
      rw [actualOddPair_form _ _ _ hAdj']
      change ‖⟪(P v:H),(actualSpatialPair (S:=S) A B x y (P v):H)⟫_ℂ‖≤_
      rw [show P=actualCropCore he a b c f S from rfl,actualCropCore_pair_difference]
      obtain ⟨Z,hZ,hnorm⟩:=hcenter a b c f hd hab hcf (y-x) h
      have hb:=actualCropCore_pair_bound X A B hAdj he a b c f (by positivity:C*√δ≥0)
        (y-x) (S.move (-(spaceVector x)) v) Z hZ hnorm
      change _≤K*‖v‖^2
      simpa only [K,JointSpectrum.move,S.unitary] using hb
    · rw [O.locality _ _ (lt_of_not_ge h),norm_zero]
      positivity
  exact O.spatial_refined hK hAnti hgc hg hg2 v

#print axioms XuGap.actualOdd_refinedLocalLimit
end XuGap
