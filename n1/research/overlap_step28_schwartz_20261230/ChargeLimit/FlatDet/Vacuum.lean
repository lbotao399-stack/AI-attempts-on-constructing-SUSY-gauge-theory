import ChargeLimit.FlatDet.Costs

/-! Return to the article's normalized massive Pfaffian. No inverse of a massless field-dependent operator is taken. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatDet

open Matrix
open Schatten (hs)
open Propagator (green flat Clean)
variable {n : Type} [Fintype n] [DecidableEq n] {A B E F U : Matrix n n ℂ}
  {x y t a b m : ℝ} {N : ℕ+} {cut : Paper.Lattice N} {V : GaugeField N}
open FlatGauge (distance amount_nn)
open FlatCost (physical scaled scaled_sq)
open Bulk (count)
variable {L : ℕ+} {W : GaugeField (N*2)}

def vacuum (cut : Paper.Lattice N) (V : GaugeField N) (m : ℝ) :=
  ‖gluinoIntegral cut V m 0‖

def reference (cut : Paper.Lattice N) (m : ℝ) := vacuum cut (trivialField N) m

lemma vacuum_nn (cut : Paper.Lattice N) (V : GaugeField N) (m : ℝ) :
    0 ≤ vacuum cut V m := norm_nonneg _

lemma reference_nn (cut : Paper.Lattice N) (m : ℝ) : 0 ≤ reference cut m :=
  norm_nonneg _

lemma square (cut : Paper.Lattice N) (hv : Paper.Regular V) (m : ℝ) :
    vacuum cut V m ^ 2 = ‖(massive cut V m).det‖ := by
  rw [vacuum,← norm_pow,gluino_sq _ _ hv]

theorem relative_square (cut : Paper.Lattice N) (hv : Paper.Regular V) (hm : 0 ≤ m) (hl : m ≤ 1) :
    ‖(1+diff cut V m).det‖ * reference cut m ^ 2 = vacuum cut V m ^ 2 := by
  rw [reference,square _ hv,square _ trivial_regular]
  have he := congrArg (fun A : FieldOp N => ‖A.det‖) (bridge cut V hm hl)
  simpa only [Matrix.det_mul,norm_mul,base] using he

lemma gauge (cut : Paper.Lattice N) (hv : Paper.Regular V)
    (g : Paper.Lattice N → SU2) (m : ℝ) :
    vacuum cut (gaugeTransform g V) m = vacuum cut V m := by
  rw [vacuum,vacuum,gluino_gauge _ _ _ hv,Matrix.mul_zero,Matrix.zero_mul]

lemma reference_pos (cut : Paper.Lattice N) (hm : 0 ≤ m) (hl : m ≤ 1) :
    0 < reference cut m := by
  have he : 0 < reference cut m ^ 2 := by
    rw [reference,square _ trivial_regular]
    exact norm_pos_iff.mpr (base_unit cut hm hl).ne_zero
  exact lt_of_le_of_ne (reference_nn _ _) (fun h => by rw [← h] at he; simp at he)

end ChargeLimit.FlatDet
