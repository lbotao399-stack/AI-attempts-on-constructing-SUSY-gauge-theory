import ChargeLimit.OrbitPatch.Mean

/-! Normalize a positive weight over all gauge images of a field. This uses the original Haar probability, including the global stabilizer. -/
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

def tilt (L : ℝ) (V : GaugeField N) := Real.exp (-L * dist V 1)

lemma tilt_cont (L : ℝ) (N : ℕ+) : Continuous (tilt (N:=N) L) :=
  (continuous_const.mul (continuous_id.dist continuous_const)).rexp

lemma tilt_pos (L : ℝ) (V : GaugeField N) : 0 < tilt L V := Real.exp_pos _

lemma mass_pos (L : ℝ) (V : GaugeField N) : 0 < mean (tilt L) V := by
  rw [mean,integral_pos_iff_support_of_nonneg
    (fun g => (tilt_pos L (gaugeTransform g V)).le) (integrable (tilt_cont L _) _)]
  have h : Function.support (fun g => tilt L (gaugeTransform g V)) = Set.univ :=
    Set.eq_univ_of_forall fun g => (tilt_pos L _).ne'
  rw [h,measure_univ]
  exact zero_lt_one

def density (L : ℝ) (V : GaugeField N) := tilt L V / mean (tilt L) V

lemma density_pos (L : ℝ) (V : GaugeField N) : 0 < density L V :=
  div_pos (tilt_pos _ _) (mass_pos _ _)

lemma density_cont (L : ℝ) (N : ℕ+) : Continuous (density (N:=N) L) :=
  (tilt_cont L _).div (mean_cont (tilt_cont L _)) fun V => (mass_pos L V).ne'

theorem unit (L : ℝ) (V : GaugeField N) : mean (density L) V = 1 := by
  rw [mean]
  simp only [density,invariant (tilt_cont _ _)]
  rw [integral_div]
  exact div_self (mass_pos L V).ne'

end ChargeLimit.OrbitPatch
