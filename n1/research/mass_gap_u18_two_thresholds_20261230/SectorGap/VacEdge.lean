import XuGap.PositiveBoundary
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Uniqueness for the derivative of a primitive on a real interval

We will apply this to translations on arbitrary Hilbert vectors. The
primitive only needs one derivative relative to the closed half-plane,
including the real axis.
-/

noncomputable section
namespace SectorGap.Exterior
open Set Filter Topology XuGap

variable {g h : ℂ → ℂ} {r : ℝ}

theorem short_constant (hd : ∀ z ∈ upperEdge, HasDerivWithinAt g (h z) upperEdge z)
    (hz : ∀ x : ℝ, |x| < r → h x = 0) {x : ℝ} (hx : |x| < r) :
    g x = g 0 := by
  let s := segment ℝ (0 : ℂ) (x : ℂ)
  have along (y : ℂ) (hy : y ∈ s) : y ∈ upperEdge ∧ ‖h y‖ ≤ 0 := by
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hy
    have small : |b*x| < r := by
      rw [abs_mul,abs_of_nonneg hb]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg x)
        (show b ≤ 1 by linarith)) hx
    rw [smul_zero,zero_add,Complex.real_smul,← Complex.ofReal_mul,hz _ small]
    exact ⟨by simp [upperEdge],(norm_zero : ‖(0:ℂ)‖ = 0).le⟩
  have sub : s ⊆ upperEdge := fun y hy => (along y hy).1
  have a := (convex_segment (𝕜 := ℝ) (0:ℂ) (x:ℂ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (hd y (sub hy)).mono sub) (fun y hy => (along y hy).2)
    (left_mem_segment ..) (right_mem_segment ..)
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at a
  exact a

theorem derivative_unique (hd : ∀ z ∈ upperEdge, HasDerivWithinAt g (h z) upperEdge z)
    (hz : ∀ᶠ x : ℝ in 𝓝 0, h x = 0) (t : ℝ) : h t = 0 := by
  obtain ⟨r,hr,small⟩ := Metric.eventually_nhds_iff.mp hz
  have zero : ∀ x : ℝ, |x| < r → h x = 0 := fun x hx =>
    small (by simpa [Real.dist_eq] using hx)
  let f (z : ℂ) := g z - g 0
  have diff : ∀ z ∈ upperEdge, HasDerivWithinAt f (h z) upperEdge z :=
    fun z a => (hd z a).sub_const _
  have all := one_sided_unique (fun z a => (diff z a).differentiableWithinAt) hr
    (fun y hy => sub_eq_zero.mpr (short_constant hd zero hy))
  exact edge_derivative_zero (x := t) (r := |t|+1) (diff t (by simp [upperEdge]))
    (fun y _ => all y) (by linarith)

#print axioms SectorGap.Exterior.short_constant
#print axioms SectorGap.Exterior.derivative_unique
end SectorGap.Exterior
