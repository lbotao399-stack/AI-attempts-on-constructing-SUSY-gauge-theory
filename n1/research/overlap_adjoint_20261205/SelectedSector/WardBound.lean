import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! One estimate for the original dotted charge on a fixed subspace.
The collision coefficient itself can diverge. -/
noncomputable section
open Set Filter Topology
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {E F W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem charge_bound (q : E →ₗ[ℂ] F) (m : E →ₗ[ℂ] W)
    (hk : ∀ x, q x = 0 → m x = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖m x‖ ≤ K * ‖q x‖ := by
  have h : LinearMap.ker q ≤ LinearMap.ker m :=
    fun x hx => LinearMap.mem_ker.mpr (hk x (LinearMap.mem_ker.mp hx))
  let L := ((LinearMap.ker q).liftQ m h).comp q.quotKerEquivRange.symm.toLinearMap
  letI := LinearMap.finiteDimensional_range q
  let C : LinearMap.range q →L[ℂ] W := ⟨L,L.continuous_of_finiteDimensional⟩
  refine ⟨‖C‖,C.opNorm_nonneg,fun x => ?_⟩
  have he : C ⟨q x,⟨x,rfl⟩⟩ = m x := by
    change (LinearMap.ker q).liftQ m h (q.quotKerEquivRange.symm ⟨q x,⟨x,rfl⟩⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  rw [←he]
  exact C.le_opNorm _

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]

theorem invariant_bound (q : E →ₗ[ℂ] F) (b : Y →ₗ[ℂ] E)
    (S : Submodule ℂ E) (m : E →ₗ[ℂ] W)
    (hk : ∀ x ∈ S, q x = 0 → ∃ y, b y = x)
    (hw : ∀ y, m (b y) = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ S, ‖m x‖ ≤ K * ‖q x‖ := by
  obtain ⟨K,hK,h⟩ := charge_bound (q.comp S.subtype) (m.comp S.subtype)
    (fun x hx => by
      obtain ⟨y,hy⟩ := hk x x.property hx
      change m x = 0
      rw [← hy,hw])
  exact ⟨K,hK,fun x hx => h ⟨x,hx⟩⟩

theorem invariant_limit (q : E →ₗ[ℂ] F) (b : Y →ₗ[ℂ] E)
    (S : Submodule ℂ E) (m : E →ₗ[ℂ] W)
    (hk : ∀ x ∈ S, q x = 0 → ∃ y, b y = x)
    (hw : ∀ y, m (b y) = 0)
    (D : ℕ → E) (hs : ∀ n, D n ∈ S)
    (h : Tendsto (fun n => q (D n)) atTop (𝓝 0)) :
    Tendsto (fun n => m (D n)) atTop (𝓝 0) := by
  obtain ⟨K,_,hK⟩ := invariant_bound q b S m hk hw
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => hK (D n) (hs n))
  simpa only [norm_zero,mul_zero] using h.norm.const_mul K

#print axioms XuGap.SelectedSector.charge_bound
#print axioms XuGap.SelectedSector.invariant_bound
#print axioms XuGap.SelectedSector.invariant_limit
end XuGap.SelectedSector
