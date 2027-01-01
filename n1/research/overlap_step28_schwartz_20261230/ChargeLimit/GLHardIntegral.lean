import ChargeLimit.GLHardError
import ChargeLimit.GLFiniteParts

/-! The integral of the physical tail differs from the fixed lattice finite part by at most a constant divided by L. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
open Annulus (radial coord region)
variable {C D : ℝ} {P Q : Base → ℝ} {p : Base} {x y : Space}

def size := ∫ x, major x

lemma size_nn : 0 ≤ size := integral_nonneg major_nn

lemma major_scale (hL : 0 < L) (C : ℝ) :
    (∫ x : Space, 2*C*L^3 * major (L • x)) = 2*C/L * size := by
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg _ major _ (hR:=hL.le),
    Annulus.finrank,smul_eq_mul,size]
  field_simp

theorem hard_integral (hp : Estimates (profile i j) C) (hL : 1 ≤ L) :
    |(∫ x in zone, approx (profile i j) L x) -
        (∫ x in zone, hard (profile i j) x)| ≤ 2*C/L * size := by
  have hl := zero_lt_one.trans_le hL
  have hc := hp.pos
  have hi := (major_int.comp_smul hl.ne').const_mul (2*C*L^3)
  rw [← integral_sub (approx_int _ _ hl) hp.hard_int,← Real.norm_eq_abs,← major_scale hl C]
  apply le_trans _ (setIntegral_le_integral (s:=zone) hi
    (Eventually.of_forall fun x => mul_nonneg (by positivity) (major_nn (L • x))))
  refine norm_integral_le_of_norm_le hi.integrableOn ?_
  filter_upwards [ae_restrict_mem zone_meas,ae_restrict_of_ae ae_pos] with x hx hn
  rw [Real.norm_eq_abs]
  exact hp.hard_error hL hx hn

end ChargeLimit.VectorLoop
