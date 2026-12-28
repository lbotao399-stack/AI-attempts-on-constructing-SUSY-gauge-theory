import XuGap.ActualTransferRotate
import XuGap.ActualNullChartRotation
import XuGap.OffsetTransfer
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace SchwartzMap
namespace XuGap
def actualRotateCompact (R:Momentum≃ₗᵢ[ℝ]Momentum) (χ:CompactTransfer):CompactTransfer where
  f:=χ.f∘R.symm
  smooth:=χ.smooth.comp R.symm.toContinuousLinearEquiv.contDiff
  compact:=χ.compact.comp_homeomorph R.symm.toHomeomorph
theorem actualRotateCompact_test (R:Momentum≃ₗᵢ[ℝ]Momentum) (χ:CompactTransfer):
    (actualRotateCompact R χ).test=actualRotateTest R χ.test:=by
  ext x
  rfl
theorem actualRotateCompact_support (R:Momentum≃ₗᵢ[ℝ]Momentum) (χ:CompactTransfer)
    {x:Momentum} (hx:x∈tsupport (actualRotateCompact R χ).f):R.symm x∈tsupport χ.f:=by
  apply closure_minimal _ (isClosed_closure.preimage R.symm.continuous) hx
  intro k hk
  exact subset_closure hk
theorem actualRotateCompact_radius (R:Momentum≃ₗᵢ[ℝ]Momentum) (χ:CompactTransfer) {D:ℝ}
    (h:∀ k:Momentum,χ.test k≠0→‖k‖≤D) (x:Momentum) (hx:(actualRotateCompact R χ).test x≠0):
    ‖x‖≤D:=by
  have hh:=h (R.symm x) (by rw [actualRotateCompact_test,actualRotateTest_apply] at hx;exact hx)
  simpa only [R.symm.norm_map] using hh
theorem actualRotateNull_patch (z:ℂ) (χ:CompactTransfer)
    (h:∀ k∈tsupport χ.f,⟪k,nullChart z⟫_ℝ≠0):
    ∀ k∈tsupport (actualRotateCompact (actualSpatialAxes (actualNullRotation z)) χ).f,⟪k,nullChart 0⟫_ℝ≠0:=by
  let R:=actualSpatialAxes (actualNullRotation z)
  intro k hk hn
  have hh:=h (R.symm k) (actualRotateCompact_support R χ hk)
  apply hh
  have he:=R.inner_map_map (R.symm k) (nullChart z)
  rw [R.apply_symm_apply] at he
  rw [←he,show R (nullChart z)=(1+Complex.normSq z) • nullChart 0 from actualNullRotation_chart z,
    real_inner_smul_right,hn,mul_zero]
#print axioms XuGap.actualRotateCompact_test
#print axioms XuGap.actualRotateCompact_support
#print axioms XuGap.actualRotateCompact_radius
#print axioms XuGap.actualRotateNull_patch
end XuGap
