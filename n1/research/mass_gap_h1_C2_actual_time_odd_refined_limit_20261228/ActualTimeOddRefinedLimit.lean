import XuGap.ActualTimeOddRefinedFamily
import XuGap.ActualSeminormStrongProduct
noncomputable section
open MeasureTheory Real Filter Topology Set Metric
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (K:ActualOperators8Labels X.fields) (i:ι) (hi:X.fields.parity i=true)
 (f:TimeTest) {r:ℝ} (hf:Function.support ⇑f⊆closedBall (0:ℝ) r)
 {E:ℝ} (he:0<E)
include K hi hf in
theorem actualTimeOdd_refinedLimit :
    ∃ C:ℝ,0≤C∧∀ a b c d {δ:ℝ},0<δ→b-a≤δ→d-c≤δ→
      ∀ (g:Spatial→ℂ),Continuous g→Integrable g→Integrable (fun x=>‖g x‖^2)→∀ v:H,
        ‖∫ y,g y • (actualSpatialOdd S ((actualPointTimeMap (X.fields.form i) f 0).linear S.resolution) y
          (actualCropCore he a b c d S v):H)‖^2≤
        (‖(actualPointTimeMap (X.fields.form i) f 0).linear S.resolution X.fields.vacuum‖^2+
          ‖(actualPointTimeMap (X.fields.form (X.fields.conjugate i)) (actualConjugateTimeTest f) 0).linear S.resolution
            X.fields.vacuum‖^2+C*√δ)*‖v‖^2*
          (volume.real (closedBall (0:Spatial) (6*(1+2*r)))*∫ x,‖g x‖^2):=by
  obtain ⟨C,hC,h⟩:=actualTimeOdd_refinedFamily X K i hi f hf he
  refine ⟨C,hC,fun a b c d δ hd hab hcd g hgc hg hg2 v=>?_⟩
  let w:=actualCropCore he a b c d S v
  let f' := actualConjugateTimeTest f
  have hf':Function.support ⇑f'⊆closedBall (0:ℝ) r:=by unfold f';rw [actualConjugateTimeTest_support];exact hf
  let A (n:ℕ):=(X.fields.smear i (actualTimeMollifiedProfile n f hf 0)).act
  let B (n:ℕ):=(X.fields.smear (X.fields.conjugate i) (actualTimeMollifiedProfile n f' hf' 0)).act
  let A₀:=(actualPointTimeMap (X.fields.form i) f 0).linear S.resolution
  let B₀:=(actualPointTimeMap (X.fields.form (X.fields.conjugate i)) f' 0).linear S.resolution
  have hA:ActualUniformSeminormRegular S A:=actualTimeMollified_uniform X i f 0 hf
  have hlimA:ActualSeminormStrongLimit S A A₀:=actualTimeMollifiedPhysical_p_limit X i f 0 hf
  have hlimB:ActualSeminormStrongLimit S B B₀:=actualTimeMollifiedPhysical_p_limit X _ f' 0 hf'
  obtain ⟨m,M,hM,hBound⟩:=hA.norm S
  have ht : Tendsto (fun n:ℕ=>∫ y,g y • (actualSpatialOdd S (A n) y w:H)) atTop
      (𝓝 (∫ y,g y • (actualSpatialOdd S A₀ y w:H))):=by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun y:Spatial=>‖g y‖*(M*S.resolution.pieces.p m w))
    · exact Eventually.of_forall fun n=>(hgc.smul ((ActualSeminormRegular.shift_cont S (hA.each S n) w).comp spaceVector.continuous)).aestronglyMeasurable
    · exact Eventually.of_forall fun n=>Eventually.of_forall fun y=>by
        rw [norm_smul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        change ‖S.translate (spaceVector y) (A n (S.translate (-(spaceVector y)) w))‖≤_
        rw [S.translate_norm]
        simpa only [actualTranslate_p_eq] using hBound n (S.translate (-(spaceVector y)) w)
    · exact hg.norm.mul_const _
    · exact Eventually.of_forall fun y=>by
        have h':Tendsto (fun n:ℕ=>(A n (S.translate (-(spaceVector y)) w):H)) atTop
            (𝓝 (A₀ (S.translate (-(spaceVector y)) w):H)):=hlimA.hilbert S _
        exact (((S.move (spaceVector y)).continuous.tendsto _).comp h').const_smul (g y)
  have hAv: Tendsto (fun n:ℕ=>‖A n X.fields.vacuum‖^2) atTop (𝓝 (‖A₀ X.fields.vacuum‖^2)):=
    (hlimA.hilbert S X.fields.vacuum).norm.pow 2
  have hBv: Tendsto (fun n:ℕ=>‖B n X.fields.vacuum‖^2) atTop (𝓝 (‖B₀ X.fields.vacuum‖^2)):=
    (hlimB.hilbert S X.fields.vacuum).norm.pow 2
  change ‖∫ y,g y • (actualSpatialOdd S A₀ y w:H)‖^2≤_
  apply le_of_tendsto_of_tendsto (ht.norm.pow 2)
    ((((hAv.add hBv).add_const (C*√δ)).mul_const (‖v‖^2)).mul_const
      (volume.real (closedBall (0:Spatial) (6*(1+2*r)))*∫ x,‖g x‖^2))
  exact Eventually.of_forall fun n=>h a b c d hd hab hcd n g hgc hg hg2 v
#print axioms XuGap.actualTimeOdd_refinedLimit
end XuGap
