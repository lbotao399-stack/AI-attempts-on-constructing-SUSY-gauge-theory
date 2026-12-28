import XuGap.ActualOriginalOddRefinedFamily
import XuGap.ActualTimeMollifiedUniform
import XuGap.ActualTimeMollifiedSupport
import XuGap.ActualConjugateTimeTest
import XuGap.ActualOriginalC1Operators8
import XuGap.ActualLocalRowRegular
import XuGap.ActualCatalogueMomentum
noncomputable section
open MeasureTheory Real Filter Topology Set Metric
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (K:ActualOperators8Labels X.fields) (i:ι) (hi:X.fields.parity i=true)
 (f:TimeTest) {r:ℝ} (hf:Function.support ⇑f⊆closedBall (0:ℝ) r)
 {E:ℝ} (he:0<E)
include K hi in
theorem actualTimeOdd_refinedFamily :
    ∃ C:ℝ,0≤C∧∀ a b c d {δ:ℝ},0<δ→b-a≤δ→d-c≤δ→
      ∀ n:ℕ,∀ (g:Spatial→ℂ),Continuous g→Integrable g→Integrable (fun x=>‖g x‖^2)→∀ v:H,
        ‖∫ y,g y • (actualSpatialOdd S (X.fields.smear i (actualTimeMollifiedProfile n f hf 0)).act y
          (actualCropCore he a b c d S v):H)‖^2≤
        (‖(X.fields.smear i (actualTimeMollifiedProfile n f hf 0)).act X.fields.vacuum‖^2+
          ‖(X.fields.smear (X.fields.conjugate i) (actualTimeMollifiedProfile n (actualConjugateTimeTest f)
            (by rw [actualConjugateTimeTest_support];exact hf) 0)).act X.fields.vacuum‖^2+C*√δ)*‖v‖^2*
          (volume.real (closedBall (0:Spatial) (6*(1+2*r)))*∫ x,‖g x‖^2):=by
  let g:=actualConjugateTimeTest f
  have hg:Function.support ⇑g⊆closedBall (0:ℝ) r:=by unfold g;rw [actualConjugateTimeTest_support];exact hf
  let A (n:ℕ):=(X.fields.smear i (actualTimeMollifiedProfile n f hf 0)).act
  let B (n:ℕ):=(X.fields.smear (X.fields.conjugate i) (actualTimeMollifiedProfile n g hg 0)).act
  have hAdj (n:ℕ) (u v:S.resolution.smooth):⟪(A n u:H),(v:H)⟫_ℂ=⟪(u:H),(B n v:H)⟫_ℂ:=by
    have h: (X.fields.smear i (actualTimeMollifiedProfile n f hf 0)).back=B n:=by
      unfold B g
      rw [actualCompactSmear_back X.fields i _ (actualTimeMollifiedProfile_compact n f hf 0),
        actualTimeMollifiedProfile_conjugate]
    have hh:⟪(A n u:H),(v:H)⟫_ℂ=⟪(u:H),((X.fields.smear i (actualTimeMollifiedProfile n f hf 0)).back v:H)⟫_ℂ:=
      (X.fields.smear i (actualTimeMollifiedProfile n f hf 0)).formal u v
    rwa [h] at hh
  let O:=closedBall (0:Momentum) (1+2*r)
  have hA (n:ℕ):A n∈actualLocalLinearRow X.fields O true:=by
    apply Submodule.subset_span
    refine ⟨i,_,actualTimeMollifiedProfile_compact n f hf 0,?_,hi,rfl⟩
    simpa only [map_zero] using actualTimeMollifiedProfile_support n f hf 0
  have hB (n:ℕ):B n∈actualLocalLinearRow X.fields O true:=by
    apply Submodule.subset_span
    refine ⟨X.fields.conjugate i,_,actualTimeMollifiedProfile_compact n g hg 0,?_,(X.fields.same i).trans hi,rfl⟩
    simpa only [map_zero] using actualTimeMollifiedProfile_support n g hg 0
  let C:=actualCatalogue_operators8 X.fields K
  have hW (D:Module.End ℂ S.resolution.smooth)
      (hD:D∈actualLocalLinearRow X.fields O true) (z:ℂ):
      D∈actualLocalVariationalOdd X (X.fields.susy.spin z) true O∧
        D∈actualLocalVariationalOdd X ((X.fields.susy.spin z)*(X.fields.susy.spin z)) false O:=by
    apply actualLocalVariational_spinSquare X D _ hD
    · intro a;exact actualCatalogue_qRow X.fields C a (p:=true) (A:=D) hD
    · intro a;exact actualCatalogue_barRow X.fields C a (p:=true) (A:=D) hD
    · intro j
      have h:=actualCatalogue_pRow X.fields C j (p:=true) (A:=D) hD
      simpa only [gradedDiff,Bool.false_eq_true,if_false] using h
  exact actualOriginalOdd_refinedCrop_family X A B hAdj (actualTimeMollified_uniform X i f 0 hf)
    (actualTimeMollified_uniform X _ g 0 hg) (fun n=>hW (A n) (hA n)) (fun n=>hW (B n) (hB n)) he
#print axioms XuGap.actualTimeOdd_refinedFamily
end XuGap
