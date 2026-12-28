import LocalBounds.BoostCover
import LocalBounds.Gradient

/-! Finite angular axes selected before any physical read is supplied. -/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ComplexConjugate ContDiff
namespace XuGap
open BoostCover
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {p q : ℕ}

theorem Compose.shell_radius : BoostCover.Test UniformGradient.shell.f := by
  refine ⟨UniformGradient.shell.smooth,closure_minimal ?_ Metric.isClosed_closedBall⟩
  intro k hk
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  apply hk
  change multiplier k - multiplier ((4:ℝ) • k) = 0
  rw [multiplier_outside _ h.le, multiplier_outside _ (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    linarith), sub_self]

theorem Compose.axes_local {A : Tensor p q →ₗ[ℂ] BoostCover.Read H}
    (S : Finset ℂ) {c : ℝ} (hc : 0 < c)
    (ha : ∀ z ∈ S, ∀ f, Test f → (∀ k ∈ tsupport f, nullDir z k ≠ 0) →
      Bound (weight p q) false (A (extreme p q z)) f)
    (hspan : Submodule.span ℂ (extreme p q '' (↑S : Set ℂ)) = ⊤)
    (v : Tensor p q) {χ : Profile} (ht : Test χ) (hr : tsupport χ ⊆ region S c) :
    Bound (weight p q) false (A v) χ := by
  have hv : v ∈ Submodule.span ℂ (extreme p q '' (↑S : Set ℂ)) := by
    rw [hspan]
    exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨z,hz,rfl⟩ := h
    exact ha z hz χ ht (fun _ h => abs_pos.mp (hc.trans (hr h z hz)))
  | zero =>
    rw [map_zero]
    exact Bound.zero_read χ
  | add x y _ _ ih ig =>
    rw [map_add]
    exact ih.add ig
  | smul a x _ ih =>
    rw [map_smul]
    exact ih.smul a


open Compose

theorem Compose.shell_axes (p q : ℕ) :
    ∃ S : Finset ℂ, Submodule.span ℂ (extreme p q '' (↑S : Set ℂ)) = ⊤ ∧
      ∀ A : Tensor p q →ₗ[ℂ] BoostCover.Read H,
      (∀ z ∈ S, ∀ f, Test f → (∀ k ∈ tsupport f, nullDir z k ≠ 0) →
        Bound (weight p q) false (A (extreme p q z)) f) →
      ∀ v, Bound (weight p q) false (A v) UniformGradient.shell.f := by
  classical
  obtain ⟨J,S,c,hg,hcov⟩ := BoostCover.angular_cover p q isOpen_univ univ_nonempty
    shell_radius.compact UniformGradient.shell_off_origin
  obtain ⟨R,_,hR⟩ := axes_span p q isOpen_univ univ_nonempty
  refine ⟨R ∪ J.biUnion S, ?_, ?_⟩
  · apply top_unique
    rw [← hR]
    exact Submodule.span_mono (image_mono (fun z hz => Finset.mem_union_left _ hz))
  intro A ax v
  refine finite_patches _ (Bound.zero_profile (A v)) (fun _ _ => Bound.add_profile) shell_radius ?_
  intro k hk
  obtain ⟨i,hi,hk'⟩ := mem_iUnion₂.mp (hcov hk)
  obtain ⟨_,hc,hspan⟩ := hg i hi
  exact ⟨region (S i) (c i),(region_open _ _).mem_nhds hk',
    fun _ ht' hr => axes_local (S i) hc (fun z hz =>
      ax z (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,hz⟩))) hspan v ht' hr⟩

#print axioms XuGap.Compose.shell_radius
#print axioms XuGap.Compose.axes_local
#print axioms XuGap.Compose.shell_axes
end XuGap
