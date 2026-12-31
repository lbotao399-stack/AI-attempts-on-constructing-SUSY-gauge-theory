import Mathlib.Analysis.Analytic.IsolatedZeros
import SectorGap.DiskControl

/-!
# Two choices of the common subtraction

Equality of the undivided physical readings on the real window
suffices. Neither the analytic continuations nor the two witness
couplings have to be identified as data.
-/

noncomputable section
open Metric Set Filter
open scoped Topology
namespace SectorGap.Multiplier

theorem extend {l r R : ℝ} (lo : 0 ≤ l) (lt : l < r)
    (hi : r ≤ R / 8) {u v : ℂ → ℂ} (du : DifferentiableOn ℂ u (ball 0 R))
    (dv : DifferentiableOn ℂ v (ball 0 R)) (eq : ∀ x ∈ Icc l r, u x = v x) :
    EqOn u v (ball 0 R) := by
  have mem : (l : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg lo]
    linarith
  refine (du.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (dv.analyticOnNhd isOpen_ball) (convex_ball (0:ℂ) R).isPreconnected mem ?_
  have t : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] l) (𝓝[≠] (l:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(Complex.continuous_ofReal.tendsto l).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun h => (show l < x from hx).ne' (Complex.ofReal_injective h)
  refine t.frequently (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsGT lt] with x hx
  exact eq _ (Ioo_subset_Icc_self hx)

theorem change {l r R M A V : ℝ} (pos : 0 < R) (lo : 0 ≤ l) (lt : l < r)
    (hi : r ≤ R / 8) {u v f g : ℂ → ℂ}
    (du : DifferentiableOn ℂ u (ball 0 R)) (dv : DifferentiableOn ℂ v (ball 0 R))
    (df : DifferentiableOn ℂ f (ball 0 R)) (dg : DifferentiableOn ℂ g (ball 0 R))
    (same : ∀ x ∈ Icc l r, Complex.exp (u x) * f x = Complex.exp (v x) * g x)
    (bf : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ Real.exp (M * V))
    (bg : ∀ z ∈ ball (0 : ℂ) R, ‖g z‖ ≤ Real.exp (M * V))
    (anchor : ∃ y : ℝ, |y| ≤ R / 8 ∧ Real.exp (-(A * V)) ≤ ‖f y‖)
    {z : ℂ} (hz : ‖z‖ ≤ R / 8) :
    (u z).re - (v z).re ≤ 3 * (M + A) * V := by
  let h (w : ℂ) := Complex.exp (u w - v w)
  have dh : DifferentiableOn ℂ h (ball 0 R) := (du.sub dv).cexp
  have id : EqOn g (fun w => h w * f w) (ball 0 R) := by
    refine extend lo lt hi dg (dh.mul df) (fun x hx => ?_)
    apply mul_left_cancel₀ (Complex.exp_ne_zero (v x))
    change Complex.exp (v x) * g x = Complex.exp (v x) * (Complex.exp (u x - v x) * f x)
    rw [← mul_assoc,← Complex.exp_add,show v x + (u x - v x) = u x by ring,same x hx]
  have b := eighth pos df dg dh (fun _ hw => id hw) bf bg anchor hz
  unfold h at b
  rw [Complex.norm_exp,Complex.sub_re,Real.exp_le_exp] at b
  exact b

end SectorGap.Multiplier

#print axioms SectorGap.Multiplier.extend
#print axioms SectorGap.Multiplier.change
