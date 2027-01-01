import ChargeLimit.Brillouin.Integrand

/-! Pass the pointwise estimate through the exact four-dimensional integral, uniformly over the full mass interval. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brillouin

open Matrix
open Propagator (flat fourier eigen momentum)
open FlatDet (reference)
open Bulk (count)
variable {N : ℕ+} {cut : Paper.Lattice N} {k : Paper.Lattice N} {m r t x y : ℝ}
open Annulus (index cell boxes)
open FiniteScreen (closedCube center period_pos)
open Dispersion (phase scalar)
variable {p q : Space}
open Propagator (label)
open FiniteScreen (near center_eq centers_int centers_sum)
variable {i : Fin 4} {z : ℤ}

def cost := 3 * ∫ p in tile, major p

lemma cost_nn : 0 ≤ cost := by
  have ht : 0 ≤ ∫ p in tile, major p := integral_nonneg fun p => by unfold major; positivity
  unfold cost
  positivity

lemma integrate {f g : Space → ℝ} (hf : IntegrableOn f tile) (hg : IntegrableOn g tile)
    (h : ∀ p ∈ tile, 0 < ‖p‖ → |f p - g p| ≤ t * major p) :
    |3 * (∫ p in tile, f p) - 3 * (∫ p in tile, g p)| ≤ cost * t := by
  rw [← mul_sub,← integral_sub hf hg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
  have he : |∫ p in tile, f p - g p| ≤ ∫ p in tile, t * major p := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (major_int.const_mul t)
    filter_upwards [ae_restrict_mem tile_meas,ae_restrict_of_ae VectorLoop.ae_pos] with p hp hn
    rw [Real.norm_eq_abs]
    exact h p hp hn
  rw [integral_const_mul] at he
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by unfold cost; ring)

theorem continuity_bound (hm : m ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) :
    |pressure m - pressure r| ≤ cost * |m^2-r^2| := by
  refine integrate (mode_int hm) (mode_int hr) fun p hp hn => ?_
  simpa only [sub_self,abs_zero,zero_add] using
    pointwise hm hr hp hn (subset hp) (by linarith only [norm_nonneg p])

end ChargeLimit.Brillouin
