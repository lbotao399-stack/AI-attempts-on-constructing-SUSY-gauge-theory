import XuGap.ActualRefinedPairVacuum
import XuGap.ActualGeneralOddPair
import XuGap.ActualSeminormRegular
import XuGap.ActualSpatialPairLocal
noncomputable section
open MeasureTheory Real Filter Topology Set Metric
open scoped InnerProductSpace SchwartzMap
namespace XuGap
open ActualUltraPreHilbert
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (A B:Module.End ℂ S.resolution.smooth)
 (hAdj:∀ u v:S.resolution.smooth,⟪(A u:H),(v:H)⟫_ℂ=⟪(u:H),(B v:H)⟫_ℂ)
 (hA:ActualSeminormRegular S A) (hB:ActualSeminormRegular S B)
 {r E:ℝ} (he:0<E)
 (hSpatial:∀ x y:Spatial,6*r<‖y-x‖→
    actualSpatialOdd S B x*actualSpatialOdd S A y+actualSpatialOdd S A y*actualSpatialOdd S B x=0)
 {M N:ℝ} (hM:0≤M) (hN:0≤N)
 (hMA:∀ x:Spatial,∀ v:H,‖actualSpatialOdd S A x (originalSmoothCut S E v)‖≤M*‖v‖)
 (hNB:∀ x:Spatial,∀ v:H,‖actualSpatialOdd S B x (originalSmoothCut S E v)‖≤N*‖v‖)
include hAdj hA hB hSpatial hM hN hMA hNB in
theorem actualOdd_coarseLocalLimit (a b c f:ℝ)
    (g:Spatial→ℂ) (hgc:Continuous g) (hg:Integrable g) (hg2:Integrable (fun x=>‖g x‖^2)) (v:H):
      ‖∫ y,g y • (actualSpatialOdd S A y (actualCropCore he a b c f S v):H)‖^2≤
        (M^2+N^2)*‖v‖^2*(volume.real (closedBall (0:Spatial) (6*r))*∫ x,‖g x‖^2):=by
  let P:=actualCropCore he a b c f S
  have hC (v:H):P v=originalSmoothCut S E (S.read (actualTransverseCropSymbol E he.le a b c f) v):=rfl
  have hn (v:H):‖S.read (actualTransverseCropSymbol E he.le a b c f) v‖≤‖v‖:=by
    simpa only [one_mul] using (S.read (actualTransverseCropSymbol E he.le a b c f)).le_of_opNorm_le
          (actualTransverseCrop_contract S E he.le a b c f) v
  have ha (x:Spatial) (v:H):‖actualSpatialOdd S A x (P v)‖≤M*‖v‖:=by
    rw [hC];exact (hMA x _).trans (mul_le_mul_of_nonneg_left (hn v) hM)
  have hb (x:Spatial) (v:H):‖actualSpatialOdd S B x (P v)‖≤N*‖v‖:=by
    rw [hC];exact (hNB x _).trans (mul_le_mul_of_nonneg_left (hn v) hN)
  have hAdj' (x:Spatial) (u v:S.resolution.smooth):
      ⟪(actualSpatialOdd S A x u:H),(v:H)⟫_ℂ=⟪(u:H),(actualSpatialOdd S B x v:H)⟫_ℂ:=
    actualShiftCore_formal S A B hAdj (spaceVector x) u v
  have hContA (v:H):Continuous (fun x:Spatial=>(actualSpatialOdd S A x (P v):H)):=
    (ActualSeminormRegular.shift_cont S hA (P v)).comp spaceVector.continuous
  have hContB (v:H):Continuous (fun x:Spatial=>(actualSpatialOdd S B x (P v):H)):=
    (ActualSeminormRegular.shift_cont S hB (P v)).comp spaceVector.continuous
  let O:=actualGeneralOddBand (fun x=>actualSpatialOdd S A x) (fun x=>actualSpatialOdd S B x) P hAdj' hM hN ha hb hContA hContB hSpatial
  exact O.spatial hgc hg hg2 v
#print axioms XuGap.actualOdd_coarseLocalLimit
end XuGap
