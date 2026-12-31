import ChargeLimit.SectorPhase
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Exact orthogonality on a finite grid of real angles, including
negative charges. The grid size is determined by the insertion count. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}

def angle (d n : ℕ) := (n:ℝ) * (2*Real.pi / d)

lemma phase_angle (d n : ℕ) (q : ℤ) :
    phase (angle d n) q = (Complex.exp (2*Real.pi*I/d)^q)^n := by
  rw [← Complex.exp_int_mul,← Complex.exp_nat_mul,phase,angle]
  push_cast
  congr 1
  ring

lemma root_sum {d : ℕ} (hd : d ≠ 0) (q : ℤ) (h : q.natAbs < d) :
    ∑ n ∈ Finset.range d, phase (angle d n) q = if q = 0 then (d:ℂ) else 0 := by
  by_cases hq : q = 0
  · simp [hq,phase_zero]
  let w := Complex.exp (2*Real.pi*I/d)
  have hw : IsPrimitiveRoot w d := Complex.isPrimitiveRoot_exp _ hd
  have hn : w^q ≠ 1 := fun he => hq
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((hw.zpow_eq_one_iff_dvd q).mp he) h)
  have he : (w^q)^d = 1 := by
    rw [← zpow_natCast,← _root_.zpow_mul,mul_comm q,_root_.zpow_mul,zpow_natCast,
      hw.pow_eq_one,_root_.one_zpow]
  simp only [if_neg hq,phase_angle]
  apply (mul_eq_zero.mp ((geom_sum_mul (w^q) d).trans (sub_eq_zero.mpr he))).resolve_right
  exact sub_ne_zero.mpr hn

def count (k : ℕ) := 4*k+1

lemma orthogonal {j q : ℤ} (hj : |j| ≤ 2*(k:ℤ)) (hq : |q| ≤ 2*(k:ℤ)) :
    (∑ n ∈ Finset.range (count k), phase (angle (count k) n) (-j) *
      phase (angle (count k) n) q) = if q = j then (count k:ℂ) else 0 := by
  have ha := abs_le.mp hj
  have hb := abs_le.mp hq
  simp only [← phase_add,← Int.cast_neg,← Int.cast_add]
  rw [root_sum (by unfold count; omega) _ (by unfold count; omega)]
  split_ifs <;> first | rfl | omega

end ChargeLimit.Sector
