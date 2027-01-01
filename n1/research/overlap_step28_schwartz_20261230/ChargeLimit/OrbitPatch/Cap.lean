import ChargeLimit.OrbitPatch.Ball

/-! The mass outside a somewhat larger chart is pointwise at most half, without any count of orbit representatives. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.OrbitPatch

open Haar (Links law Edge)
open Force (chord)
open Bulk (count rotations bump)
variable {N : ℕ+} {r s t β δ R L : ℝ} {g h : Links (Lattice N)}
  {V W : GaugeField N} {a b u v : SU2} {f k : GaugeField N → ℝ}

def clip (L R : ℝ) (V : GaugeField N) := Bulk.bump R V * density L V

lemma clip_cont (L R : ℝ) (N : ℕ+) : Continuous (clip (N:=N) L R) :=
  (Bulk.bump_cont (Edge N) R).mul (density_cont L N)

lemma clip_nn (L R : ℝ) (V : GaugeField N) : 0 ≤ clip L R V :=
  mul_nonneg (Bulk.bump_nn V R) (density_pos L V).le

lemma clip_le (L R : ℝ) (V : GaugeField N) : clip L R V ≤ density L V :=
  mul_le_of_le_one_left (density_pos L V).le (Bulk.bump_le V R)

lemma clip_support (hR : 0 < R) (h : clip L R V ≠ 0) : dist V 1 < R :=
  Bulk.supported hR (left_ne_zero_of_mul h)

lemma loss (hb : 0 ≤ β) (hδ : 0 < δ) (hv : dist V 1 ≤ δ)
    (h : 2 ≤ Real.exp (β*δ) * Gibbs.mass δ) (g : Links (Lattice N)) :
    density (β * count N) (gaugeTransform g V) ≤
      1/2 + clip (β * count N) (8*δ) (gaugeTransform g V) := by
  by_cases hh : dist (gaugeTransform g V) 1 ≤ 8*δ/2
  · rw [clip,Bulk.full (by positivity) hh,one_mul]
    linarith
  refine le_add_of_le_of_nonneg ?_ (clip_nn ..)
  have hp : 0 ≤ β * count N := by positivity
  rw [density,invariant (tilt_cont ..),div_le_iff₀ (mass_pos _ _)]
  have he := (pay N h).trans (inner hp hδ hv)
  have hl : tilt (β * count N) (gaugeTransform g V) ≤ Real.exp (-(β * count N)*(4*δ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith only [hh]) (neg_nonpos.mpr hp))
  linarith only [he,hl]

end ChargeLimit.OrbitPatch
