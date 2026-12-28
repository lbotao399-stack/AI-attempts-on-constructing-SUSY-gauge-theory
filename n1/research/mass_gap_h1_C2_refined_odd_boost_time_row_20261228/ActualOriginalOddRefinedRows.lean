import XuGap.ActualOriginalOddRefined
import XuGap.ActualOriginalC1Operators8
import XuGap.ActualLocalRowRegular
import XuGap.ActualCatalogueMomentum
noncomputable section
open MeasureTheory Real Filter Topology Set Metric
open scoped InnerProductSpace SchwartzMap
namespace XuGap
set_option maxHeartbeats 600000
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (A:Module.End ℂ S.resolution.smooth) {r:ℝ} {E:ℝ} (he:0<E)
theorem actualOriginalOdd_refinedRows (K:ActualOperators8Labels X.fields)
 (hA:A∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) true):
    ∃ B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) true,
      (∀ u v:S.resolution.smooth,⟪(A u:H),(v:H)⟫_ℂ=⟪(u:H),(B v:H)⟫_ℂ)∧
    ∃ C:ℝ,0≤C∧∀ a b c f {δ:ℝ},0<δ→b-a≤δ→f-c≤δ→
      ∀ (g:Spatial→ℂ),Continuous g→Integrable g→Integrable (fun x=>‖g x‖^2)→∀ v:H,
        ‖∫ y,g y • (actualSpatialOdd S A y (actualCropCore he a b c f S v):H)‖^2≤
        (‖A X.fields.vacuum‖^2+‖B X.fields.vacuum‖^2+C*√δ)*‖v‖^2*
          (volume.real (closedBall (0:Spatial) (6*r))*∫ x,‖g x‖^2):=by
  obtain ⟨B,hB,hAdj⟩:=actualLocalRow_formalAdj X.fields hA
  let C:=actualCatalogue_operators8 X.fields K
  have hW (D:Module.End ℂ S.resolution.smooth)
      (hD:D∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) true) (z:ℂ):
      D∈actualLocalVariationalOdd X (X.fields.susy.spin z) true (closedBall (0:Momentum) r)∧
        D∈actualLocalVariationalOdd X ((X.fields.susy.spin z)*(X.fields.susy.spin z)) false (closedBall (0:Momentum) r):=by
    apply actualLocalVariational_spinSquare X D _ hD
    · intro a; exact actualCatalogue_qRow X.fields C a (p:=true) (A:=D) hD
    · intro a; exact actualCatalogue_barRow X.fields C a (p:=true) (A:=D) hD
    · intro j
      have h:=actualCatalogue_pRow X.fields C j (p:=true) (A:=D) hD
      simpa only [gradedDiff,Bool.false_eq_true,if_false] using h
  exact ⟨B,hB,hAdj,actualOriginalOdd_refinedCrop X A B hAdj
    (actualLocalRow_regular X.fields hA) (actualLocalRow_regular X.fields hB)
    (hW A hA) (hW B hB) he⟩
#print axioms XuGap.actualOriginalOdd_refinedRows
end XuGap
