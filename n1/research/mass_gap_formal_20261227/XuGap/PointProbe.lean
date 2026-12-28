import XuGap.LocalStress
import XuGap.PhysicalSmear

/-!
# Extracting a point matrix element from tests in one fixed cone
-/
noncomputable section
open Filter Topology Set
open scoped ContDiff ENat
namespace XuGap

open MeasureTheory Metric

def spacetimeBump (b : ContDiffBump (0:Momentum)) : SpaceTest :=
  compactSchwartz (f := fun x => (b.normed volume x : ℂ))
    (Complex.ofRealCLM.contDiff.comp (b.contDiff_normed (n := ⊤)))
    (b.hasCompactSupport_normed.comp_left (g := Complex.ofReal) (by simp))

theorem spacetimeBump_compact (b : ContDiffBump (0:Momentum)) :
    HasCompactSupport (⇑(spacetimeBump b) : Momentum → ℂ) :=
  b.hasCompactSupport_normed.comp_left (g := Complex.ofReal) (by simp)

theorem spacetimeBump_local (b : ContDiffBump (0:Momentum))
    (h : ∀ x ∈ ball (0:Momentum) b.rOut, x ∈ localCone 1) :
    tsupport (spacetimeBump b) ⊆ localCone 1 := by
  apply closure_minimal _ (localCone_closed 1)
  intro x hx
  apply h
  rw [← b.support_normed_eq (μ := volume)]
  exact fun e => hx (show (b.normed volume x : ℂ) = 0 by rw [e,Complex.ofReal_zero])

theorem point_by_tests (g : Momentum → ℂ) (hg : Continuous g)
    (h : ∀ f : SpaceTest, HasCompactSupport ⇑f → tsupport f ⊆ localCone 1 →
      (∫ x, f x * g x) = 0) : g 0 = 0 := by
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  have he : ∀ᶠ x in 𝓝 (0:Momentum),
      x ∈ localCone 1 ∧ ‖g 0 - g x‖ < ‖g 0‖/2 := by
    have hu := (timePart.continuous.norm.add spatialPart.continuous.norm).tendsto 0
    have hv := ((continuous_const (y := g 0)).sub hg).norm.tendsto (0:Momentum)
    filter_upwards [hu.eventually (gt_mem_nhds (b := (1:ℝ)) (by simp)),
      hv.eventually (gt_mem_nhds (b := ‖g 0‖ / 2) (by rw [sub_self,norm_zero]; exact half_pos hp))] with x hx hy
    exact ⟨le_of_lt hx,hy⟩
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp he
  let b : ContDiffBump (0:Momentum) := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  have hb := h _ (spacetimeBump_compact b) (spacetimeBump_local b (fun x hx => (hd hx).1))
  have hz : (∫ x, b.normed volume x • g x) = 0 := by
    simp_rw [Complex.real_smul]
    exact hb
  have hi : Integrable (fun x => b.normed volume x • g x) :=
    (b.continuous_normed.smul hg).integrable_of_hasCompactSupport b.hasCompactSupport_normed.smul_right
  have hid : g 0 = ∫ x, b.normed volume x • (g 0 - g x) := by
    simp_rw [smul_sub]
    rw [integral_sub (b.integrable_normed.smul_const _) hi,b.integral_normed_smul,hz,sub_zero]
  have hbound : ‖g 0‖ ≤ ‖g 0‖ / 2 := by
    conv_lhs => rw [hid]
    have hw : (∫ x, b.normed volume x * (‖g 0‖/2)) = ‖g 0‖/2 := by
      rw [integral_mul_const,b.integral_normed,one_mul]
    refine (norm_integral_le_of_norm_le (b.integrable_normed.mul_const (‖g 0‖/2)) ?_).trans_eq hw
    filter_upwards with x
    by_cases hx : b.normed volume x = 0
    · simp [hx]
    have hs : x ∈ Function.support (b.normed volume) := hx
    rw [b.support_normed_eq] at hs
    rw [norm_smul,Real.norm_of_nonneg (b.nonneg_normed _)]
    exact mul_le_mul_of_nonneg_left (hd hs).2.le (b.nonneg_normed _)
  linarith

#print axioms XuGap.spacetimeBump_compact
#print axioms XuGap.spacetimeBump_local
#print axioms XuGap.point_by_tests

end XuGap
