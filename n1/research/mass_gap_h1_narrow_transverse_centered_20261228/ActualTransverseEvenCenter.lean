import XuGap.ActualCroppedEvenShell
import XuGap.ActualCroppedCenteredSum
import XuGap.ActualMovingRings
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι) {E:ℝ} (he:0<E)
theorem actualCroppedOddBox_fromFull (z:ℂ) (a b c d:ℝ) (Y:H→L[ℂ] H) {K:ℝ}
    (_hK:0≤K) (hFull:∀ (w:Fin 3→ℝ), (∀ i,0<w i)→∀ x:Momentum,
      ‖∫ y,boxKernel spatialKernel w 0 y • bandAct
        (X.fields.susy.scaledRealCut z X.energy he (by norm_num:0<(1:ℝ))) false
        (S.moving Y E 1 (x+spaceVector y))‖≤K*√(w 0*w 1*w 2))
    (w:Fin 3→ℝ) (hw:∀ i,0<w i) (x:Momentum):
    ‖∫ y,boxKernel spatialKernel w 0 y • bandAct
        (X.fields.susy.scaledRealCut z X.energy he (by norm_num:0<(1:ℝ))) false
        (S.moving (S.read (actualTransverseCropSymbol E he.le a b c d)*Y*
          S.read (actualTransverseCropSymbol E he.le a b c d)) E 1 (x+spaceVector y))‖≤
      K*√(w 0*w 1*w 2):=by
  let f:=actualTransverseCropSymbol E he.le a b c d
  let F:=S.read f
  let Q:=X.fields.susy.scaledRealCut z X.energy he (by norm_num:0<(1:ℝ))
  have hf:=actualTransverseCrop_bounded E he.le a b c d
  have hF:=actualTransverseCrop_contract S E he.le a b c d
  have hQF:=actualRealCut_commCrop X E he 1 (by norm_num) z a b c d
  let D (y:Spatial):=bandAct Q false (S.moving Y E 1 (x+spaceVector y))
  have hreg:RegularBand (fun x=>bandAct Q false (S.moving Y E 1 x)):=
    (S.moving_regular Y he.le 1).act Q false
  have hcont:Continuous D:=hreg.cont.comp (continuous_const.add spaceVector.continuous)
  obtain ⟨M,hM⟩:=hreg.bdd
  have hi:=spatial_smear_integrable (boxKernel_integrable spatialKernel hw 0).1 hcont
    (fun y=>hM (x+spaceVector y))
  have hEq (y:Spatial):bandAct Q false (S.moving (F*Y*F) E 1 (x+spaceVector y))=F*D y*F:=by
    rw [actualCropped_moving S hf Y E 1 _]
    exact actualBandAct_sandwich Q F _ F hQF hQF
  change ‖∫ y,boxKernel spatialKernel w 0 y • bandAct Q false
    (S.moving (F*Y*F) E 1 (x+spaceVector y))‖≤_
  simp_rw [hEq]
  have hh:(∫ y,boxKernel spatialKernel w 0 y • (F*D y*F))=
    F*(∫ y,boxKernel spatialKernel w 0 y • D y)*F:=by
    rw [←integral_const_mul_of_integrable hi,←integral_mul_const_of_integrable (hi.const_mul F)]
    simp only [mul_smul_comm,smul_mul_assoc]
  rw [hh]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hF).trans
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hF).trans (hFull w hw x))))

theorem actualCropped_centerRings (K:ℂ→ℝ) (hK:∀ z,0≤K z):
    ∃ C:ℝ,0≤C ∧ ∀ (a b c d:ℝ) {δ:ℝ},0<δ→b-a≤δ→d-c≤δ→
      ∀ (Y:H→L[ℂ] H), (∀ z (w:Fin 3→ℝ),(∀ i,0<w i)→∀ x:Momentum,
        ‖∫ y,boxKernel spatialKernel w 0 y • bandAct
          (X.fields.susy.scaledRealCut z X.energy he (by norm_num:0<(1:ℝ))) false
          (S.moving Y E 1 (x+spaceVector y))‖≤K z*√(w 0*w 1*w 2))→
      ∀ τ:ℝ,0<τ→
      ‖shellRead centerRing.test τ (S.moving
        (S.read (actualTransverseCropSymbol E he.le a b c d)*Y*
          S.read (actualTransverseCropSymbol E he.le a b c d)) E 1)‖≤
        C*actualNarrowShellCost δ τ:=by
  obtain ⟨n,f,q,hf,heq⟩:=angular_cover 1 1 centerRing centerRing_zero
  let z (i:Fin n):=(q i).z 0
  have hi (i:Fin n)(k:Momentum)(h:k∈tsupport (f i).f):
      ⟪k,(2:ℝ) • nullChart (z i)⟫_ℝ≠0:=by
    rw [real_inner_smul_right]
    exact mul_ne_zero two_ne_zero (Set.mem_iInter.mp (hf i h).2 0)
  choose u hu hs using fun i=>patch_divide (f i) _ (hi i)
  let cst (i:Fin n):=2*spinCost (z i)*√E*shellCost (u i)*K (z i)*(8*√8)
  have hc (i:Fin n):0≤cst i:=by
    have h1:=spinCost_nonneg (z i)
    have h2:=shellCost_nonneg (u i)
    have h3:=hK (z i)
    unfold cst
    positivity
  refine ⟨∑ i,cst i,Finset.sum_nonneg (fun i _=>hc i),?_⟩
  intro a b c d δ hd hab hcd Y hFull τ ht
  obtain ⟨grid⟩:=band_grid he.le
  let F:=S.read (actualTransverseCropSymbol E he.le a b c d)
  rw [shellRead_pieces (S.moving_regular (F*Y*F) he.le 1) τ centerRing f heq,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _=>?_))
  exact actualCropped_evenShell X he (z i) grid a b c d Y hd hab hcd (hK (z i))
    (fun w hw x=>actualCroppedOddBox_fromFull X he (z i) a b c d Y (hK (z i)) (hFull (z i)) w hw x)
    ht (fun k h'=>radius_of_subtest (g:=f i) (χ:=centerRing)
      (fun _ t=>(hf i t).1) (fun _=>centerRing_bound) _ (hs i k h')) (hu i)

theorem actualTransverse_centered (K:ℂ→ℝ) (hK:∀ z,0≤K z) :
  ∃ C:ℝ,0≤C ∧ ∀ (a b c d:ℝ) {δ:ℝ},0<δ→b-a≤δ→d-c≤δ→
    ∀ Y:H→L[ℂ] H,
      Tendsto (fun n:ℕ=>shellRead centerTest.test (shrinkingTransfer E n) (S.moving Y E 1)) atTop (𝓝 0)→
      (∀ z (w:Fin 3→ℝ),(∀ i,0<w i)→∀ x:Momentum,
        ‖∫ y,boxKernel spatialKernel w 0 y • bandAct
          (X.fields.susy.scaledRealCut z X.energy he (by norm_num:0<(1:ℝ))) false
          (S.moving Y E 1 (x+spaceVector y))‖≤K z*√(w 0*w 1*w 2))→
      ‖S.moving (S.read (actualTransverseCropSymbol E he.le a b c d)*Y*
        S.read (actualTransverseCropSymbol E he.le a b c d)) E 1 0‖≤C*√δ:=by
  obtain ⟨C,hC,hh⟩:=actualCropped_centerRings X he K hK
  refine ⟨4*C,by positivity,fun a b c d δ hd hab hcd Y hLow hFull=>?_⟩
  exact actualCropped_centered_bound S (actualTransverseCrop_bounded E he.le a b c d) Y he hd hC hLow
    (fun n=>hh a b c d hd hab hcd Y hFull _ (shrinkingTransfer_pos he n))

#print axioms XuGap.actualCroppedOddBox_fromFull
#print axioms XuGap.actualCropped_centerRings
#print axioms XuGap.actualTransverse_centered
end XuGap
