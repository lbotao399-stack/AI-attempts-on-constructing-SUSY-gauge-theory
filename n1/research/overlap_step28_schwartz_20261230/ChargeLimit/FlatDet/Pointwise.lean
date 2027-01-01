import ChargeLimit.FlatDet.Uniform

/-! Deterministic Pfaffian comparison on the original fine field. The result involves only its action, an arbitrary integer length, the mass and the free partition factor. -/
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

def cost (N L : ℕ+) (s : ℝ) :=
  10^21 * (120 * (count N:ℝ) / L.val + 960 * (L.val:ℝ)^2 * s)

lemma select (W : GaugeField (N*2)) (h : L.val ≤ N.val) :
    ∃ g : Paper.Lattice N → SU2,
    price (gaugeTransform g (fermionLinks W)) ≤ cost N L (Force.action W) := by
  obtain ⟨g,hg⟩ := FlatGauge.control W h
  exact ⟨g,mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 10^21)⟩

theorem above (cut : Paper.Lattice N) (hv : Paper.Regular (fermionLinks W))
    (hm : 0 ≤ m) (hl : m ≤ 1) (h : L.val ≤ N.val) :
    vacuum cut (fermionLinks W) m ≤
      Real.exp (cost N L (Force.action W)) * reference cut m := by
  obtain ⟨g,hg⟩ := select W h
  have he := vacuum_upper cut (regular_gauge _ g hv) hm hl
  rw [gauge cut hv] at he
  exact he.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hg) (reference_nn _ _))

theorem below (cut : Paper.Lattice N) (hv : Paper.Regular (fermionLinks W))
    (hm : 0 < m) (hl : m ≤ 1) (h : L.val ≤ N.val) :
    Real.exp (-(tax m * cost N L (Force.action W))) * reference cut m ≤
      vacuum cut (fermionLinks W) m := by
  obtain ⟨g,hg⟩ := select W h
  have he := vacuum_lower cut (regular_gauge _ g hv) hm hl
  rw [gauge cut hv] at he
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left hg (tax_nn m)))) (reference_nn _ _)).trans he

end ChargeLimit.FlatDet
