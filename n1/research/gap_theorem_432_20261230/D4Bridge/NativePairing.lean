import D4Bridge.LocalRows
import D4Bridge.NativeShift
import XuGap.ActualNativeD3Contract
import XuGap.ActualSameCoreWard

/-! The four translated relations hold on each original smooth domain.
Only the variation of the first field uses the Ward hypothesis. -/

noncomputable section

open MeasureTheory Filter Topology Set Metric

open scoped SchwartzMap InnerProductSpace FourierTransform

namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
    {ι L : Type*} [Group L] [TopologicalSpace L]
    (X : ContinuumSector S L ι) (a : ι) (e : ℕ → ℝ)
    (U : Ultrafilter ℕ) (he : ∀ i, 0 < e i) (hu : ∀ i, e i ≤ 1)

variable {η : ℝ} {f : SpaceTest} (hf : LocalTest η f)

theorem spin_moves (x : Momentum) (z : ℂ) (v : (actualJointSpectrum U S e (fun i => (he i).le) he).resolution.smooth) :
    (actualNativeSuperalgebra X e he U).spin z ((actualJointSpectrum U S e (fun i => (he i).le) he).translate x v) = (actualJointSpectrum U S e (fun i => (he i).le) he).translate x ((actualNativeSuperalgebra X e he U).spin z v) := by
  have h := (actualNativeD3_contract X U e he).2.2.2
  simp only [Superalgebra.spin,Superalgebra.spinQ,Superalgebra.spinBar,
    LinearMap.add_apply,LinearMap.smul_apply,h.1,h.2.1]
  apply Subtype.ext
  simp only [JointSpectrum.translate,Submodule.coe_add,Submodule.coe_smul_of_tower,
    map_add,map_smul]

theorem grade_moves (x : Momentum) (v : (actualJointSpectrum U S e (fun i => (he i).le) he).resolution.smooth) :
    (actualNativeGrading X e he U).core ((actualJointSpectrum U S e (fun i => (he i).le) he).translate x v) = (actualJointSpectrum U S e (fun i => (he i).le) he).translate x ((actualNativeGrading X e he U).core v) := by
  apply Subtype.ext
  exact DFunLike.congr_fun ((actualNativeD3_contract X U e he).2.2.1 (splitPosition x)).eq v.val

end XuGap.NativeSchwartz
