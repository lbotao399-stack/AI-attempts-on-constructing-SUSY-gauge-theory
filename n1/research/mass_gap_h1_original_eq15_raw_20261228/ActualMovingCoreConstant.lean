import XuGap.RecoverCentered
import XuGap.RealCutoff
import XuGap.PhysicalBand
import XuGap.ActualMovingCore
noncomputable section
open Filter Topology MeasureTheory
open scoped InnerProductSpace SchwartzMap
namespace XuGap
theorem actualShellShift_rescale {r τ : ℝ} (_hr : 0<r) (hτ : 0<τ) (y : Momentum) :
    r • shellShift τ y=shellShift (τ/r) y := by
  rw [shellShift_apply,shellShift_apply,smul_smul]
  congr 1
  field_simp [_hr.ne',hτ.ne']; ring_nf

theorem actualExcludesConstant_scale {r : ℝ} (hr : 0<r) {f : Momentum→ℂ}
    (h : ExcludesConstant f) : ExcludesConstant (fun x=>f (r • x)) := by
  intro z M hM
  apply h z M
  intro x
  simpa only [smul_inv_smul₀ hr.ne'] using hM (r⁻¹ • x)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : JointSpectrum H) (G : Superalgebra S.resolution.smooth)
  (p : EnergyCut (G.P 0) S.cut) (B : Module.End ℂ S.resolution.smooth) (Y : H→L[ℂ] H)

include S in
theorem actualMovingCore_constant {E r τ : ℝ} (he : 0<E) (hr : 0<r) (hτ : 0<τ)
    (hY : ∀ v:H,Y v=S.cut E (B (p.core he.le v))) (g : 𝓢(Momentum,ℂ))
    (hConst : ∀ (u v : S.resolution.smooth),
      ExcludesConstant (spaceSmear (inverseKernel g)
        (fun x=>⟪(u:H),(S.shiftCore x B v:H)⟫_ℂ) (τ/r)))
    (u v : H) :
    ExcludesConstant (fun x=>⟪u,shellRead g τ (fun y=>S.moving Y E r (x+y)) v⟫_ℂ) := by
  have heq (x : Momentum) : ⟪u,S.moving Y E r x v⟫_ℂ=
      ⟪(p.core he.le u:H),(S.shiftCore (r • x) B (p.core he.le v):H)⟫_ℂ := by
    rw [actualMoving_core S G p he B Y hY x v,← (S.cut_band E).hermitian]
    rfl
  simp_rw [shellRead_element (S.moving_regular Y he.le r),heq]
  have h := actualExcludesConstant_scale hr (hConst (p.core he.le u) (p.core he.le v))
  convert h using 1
  funext x
  unfold spaceSmear
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_add,actualShellShift_rescale hr hτ]

#print axioms XuGap.actualShellShift_rescale
#print axioms XuGap.actualExcludesConstant_scale
#print axioms XuGap.actualMovingCore_constant
end XuGap