import ChargeLimit.GLBand

/-! The normalized homogeneous annulus contributes exactly the logarithm, with its full support inside the integration cube. -/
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

lemma band_int (hL : 0 < L) (i j : Fin 4) : Integrable (scaled L (band i j L)) :=
  scaled_int ((density_int i j L).integrable_indicator (Annulus.meas L)) hL

lemma band_integral (e : i ≠ j) (hL : 1 ≤ L) :
    (∫ x in zone, scaled L (band i j L) x) = zoneVolume * (beta * Real.log L) := by
  have hl := zero_lt_one.trans_le hL
  have he : zone.indicator (scaled L (band i j L)) = scaled L (band i j L) := by
    funext x
    by_cases h : x ∈ zone
    · exact Set.indicator_of_mem h _
    rw [Set.indicator_of_notMem h,band_zero hl _ _ h]
  rw [← integral_indicator zone_meas,he,scaled_integral hl,band,
    integral_indicator (Annulus.meas L),angular e hL]

lemma separate (i j : Fin 4) (hL : 1 ≤ L) :
    raw i j L = fun x => approx (profile i j) L x + scaled L (soft i j) x +
      scaled L (band i j L) x + edge i j x := by
  funext x
  rw [raw_split i j (zero_lt_one.trans_le hL)]
  have he : scaled L (soft i j) x = scaled L (cap (profile i j)) x -
      scaled L (tailTerm i j) x := by rw [scaled,scaled,scaled,soft,mul_sub]
  rw [he,tail_split hL,scaled]
  ring

end ChargeLimit.VectorLoop
