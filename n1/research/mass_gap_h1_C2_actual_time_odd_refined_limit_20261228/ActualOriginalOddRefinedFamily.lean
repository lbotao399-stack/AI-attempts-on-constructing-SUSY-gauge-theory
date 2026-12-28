import XuGap.ActualCropPairBound
import XuGap.ActualUniformWardBox
import XuGap.ActualPairCenterCropFamily
import XuGap.ActualSpatialPairLocal
noncomputable section
open MeasureTheory Real Filter Topology Set Metric
open scoped InnerProductSpace SchwartzMap
namespace XuGap
open ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (A B:ℕ→Module.End ℂ S.resolution.smooth)
 (hAdj:∀ n:ℕ,∀ u v:S.resolution.smooth,⟪(A n u:H),(v:H)⟫_ℂ=⟪(u:H),(B n v:H)⟫_ℂ)
 (hA:ActualUniformSeminormRegular S A) (hB:ActualUniformSeminormRegular S B)
 {r:ℝ}
 (hWardA:∀ n:ℕ,∀ z:ℂ,A n∈actualLocalVariationalOdd X (X.fields.susy.spin z) true (closedBall (0:Momentum) r)∧
    A n∈actualLocalVariationalOdd X ((X.fields.susy.spin z)*(X.fields.susy.spin z)) false (closedBall (0:Momentum) r))
 (hWardB:∀ n:ℕ,∀ z:ℂ,B n∈actualLocalVariationalOdd X (X.fields.susy.spin z) true (closedBall (0:Momentum) r)∧
    B n∈actualLocalVariationalOdd X ((X.fields.susy.spin z)*(X.fields.susy.spin z)) false (closedBall (0:Momentum) r))
 {E:ℝ} (he:0<E)
include hAdj hA hB hWardA hWardB in
theorem actualOriginalOdd_refinedCrop_family :
    ∃ C:ℝ,0≤C∧∀ a b c f {δ:ℝ},0<δ→b-a≤δ→f-c≤δ→
      ∀ n:ℕ,∀ (g:Spatial→ℂ),Continuous g→Integrable g→Integrable (fun x=>‖g x‖^2)→∀ v:H,
        ‖∫ y,g y • (actualSpatialOdd S (A n) y (actualCropCore he a b c f S v):H)‖^2≤
        (‖A n X.fields.vacuum‖^2+‖B n X.fields.vacuum‖^2+C*√δ)*‖v‖^2*
          (volume.real (closedBall (0:Spatial) (6*r))*∫ x,‖g x‖^2):=by
  obtain ⟨C,hC,hcenter⟩:=actualOriginalPair_centerCrop_family X A B hAdj hA hB hWardA hWardB he (6*r)
  refine ⟨C,hC,fun a b c f δ hd hab hcf n g hgc hg hg2 v=>?_⟩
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
  obtain ⟨M,hM,hMA⟩:=hBound (A n) (hA.each S n)
  obtain ⟨N,hN,hNB⟩:=hBound (B n) (hB.each S n)
  have hAdj' (x:Spatial) (u v:S.resolution.smooth):
      ⟪(actualSpatialOdd S (A n) x u:H),(v:H)⟫_ℂ=⟪(u:H),(actualSpatialOdd S (B n) x v:H)⟫_ℂ:=
    actualShiftCore_formal S (A n) (B n) (hAdj n) (spaceVector x) u v
  have hContA (v:H):Continuous (fun x:Spatial=>(actualSpatialOdd S (A n) x (P v):H)):=
    (ActualSeminormRegular.shift_cont S (hA.each S n) (P v)).comp spaceVector.continuous
  have hContB (v:H):Continuous (fun x:Spatial=>(actualSpatialOdd S (B n) x (P v):H)):=
    (ActualSeminormRegular.shift_cont S (hB.each S n) (P v)).comp spaceVector.continuous
  have hLoc (x y:Spatial) (h:6*r<‖y-x‖):
      actualSpatialOdd S (B n) x*actualSpatialOdd S (A n) y+actualSpatialOdd S (A n) y*actualSpatialOdd S (B n) x=0:=
    actualSpatialPair_local X (A n) (B n) (hWardA n 0).1.1 (hWardB n 0).1.1 h
  let O:=actualGeneralOddBand (fun x=>actualSpatialOdd S (A n) x) (fun x=>actualSpatialOdd S (B n) x) P hAdj' hM hN hMA hNB hContA hContB hLoc
  let K:=‖A n X.fields.vacuum‖^2+‖B n X.fields.vacuum‖^2+C*√δ
  have hK:0≤K:=by unfold K;positivity
  have hAnti (x y:Spatial) (v:H):‖⟪O.A x v,O.A y v⟫_ℂ+⟪O.B y v,O.B x v⟫_ℂ‖≤K*‖v‖^2:=by
    by_cases h:‖y-x‖≤6*r
    · change ‖⟪(actualSpatialOdd S (A n) x (P v):H),(actualSpatialOdd S (A n) y (P v):H)⟫_ℂ+
        ⟪(actualSpatialOdd S (B n) y (P v):H),(actualSpatialOdd S (B n) x (P v):H)⟫_ℂ‖≤_
      rw [actualOddPair_form _ _ _ hAdj']
      change ‖⟪(P v:H),(actualSpatialPair (S:=S) (A n) (B n) x y (P v):H)⟫_ℂ‖≤_
      rw [show P=actualCropCore he a b c f S from rfl,actualCropCore_pair_difference]
      obtain ⟨Z,hZ,hnorm⟩:=hcenter a b c f hd hab hcf n (y-x) h
      have hb:=actualCropCore_pair_bound X (A n) (B n) (hAdj n) he a b c f (by positivity:C*√δ≥0)
        (y-x) (S.move (-(spaceVector x)) v) Z hZ hnorm
      change _≤K*‖v‖^2
      simpa only [K,JointSpectrum.move,S.unitary] using hb
    · rw [O.locality _ _ (lt_of_not_ge h),norm_zero]
      positivity
  exact O.spatial_refined hK hAnti hgc hg hg2 v

#print axioms XuGap.actualOriginalOdd_refinedCrop_family
end XuGap
