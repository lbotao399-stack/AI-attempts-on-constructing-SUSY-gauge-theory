import ChargeLimit.Brillouin.Smooth

/-! A single estimate for simultaneous changes of momentum and squared mass. The denominator is a lower bound for both positive samples. -/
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

lemma log_sub (ht : 0 < t) (hx : t ≤ x) (hy : t ≤ y) :
    Real.log x - Real.log y ≤ |x-y| / t := by
  have ha := ht.trans_le hx
  have hb := ht.trans_le hy
  rw [← Real.log_div ha.ne' hb.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ha hb)).trans ?_
  rw [← div_self hb.ne',← sub_div]
  exact (div_le_div_of_nonneg_right (le_abs_self _) hb.le).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) ht hy)

lemma log_abs (ht : 0 < t) (hx : t ≤ x) (hy : t ≤ y) :
    |Real.log x - Real.log y| ≤ |x-y| / t := by
  rw [abs_sub_le_iff]
  exact ⟨log_sub ht hx hy,by rw [abs_sub_comm]; exact log_sub ht hy hx⟩

lemma momentum_change (hm : m ∈ Icc (0:ℝ) 1) (p q : Space) :
    |value m p - value m q| ≤ |symbol p - symbol q| := by
  rw [value,value,MassBound.factor,MassBound.factor,add_sub_add_left_eq_sub,
    ← mul_sub,abs_mul,abs_of_nonneg (MassBound.complement hm.1 hm.2)]
  exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (sq_nonneg _))

lemma mass_change (p : Space) (m r : ℝ) :
    |value m p - value r p| ≤ |m^2-r^2| := by
  have hh : value m p - value r p = (m^2-r^2)*(1-symbol p) := by
    unfold value MassBound.factor
    ring
  rw [hh,abs_mul,abs_of_nonneg (sub_nonneg.mpr (symbol_mem p).2)]
  exact mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (symbol_mem p).1)

end ChargeLimit.Brillouin
