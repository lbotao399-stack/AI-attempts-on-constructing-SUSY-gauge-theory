import ExactContacts.MassNumerator

/-!
# Uniform relative approximation by a strictly positive ordinary mass
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

theorem ratio_shift {x y a b c t : ℝ} (h : 0 ≤ x) (z : 0 < a) (v : a ≤ b)
    (k : 0 ≤ c) (p : 0 ≤ t) (u : |y-x| ≤ t*x) (w : |b-a| ≤ t*a) :
    |c*y/b - c*x/a| ≤ 2*t*(c*x/a) := by
  have j := z.trans_le v
  rw [abs_le] at u w ⊢
  rw [div_sub_div _ _ j.ne' z.ne',le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  have r := mul_le_mul_of_nonneg_left v (show 0 ≤ 2*t*c*x by positivity)
  have l := mul_le_mul_of_nonneg_left u.1 (mul_nonneg k z.le)
  have m := mul_le_mul_of_nonneg_left u.2 (mul_nonneg k z.le)
  have n := mul_le_mul_of_nonneg_left w.1 (mul_nonneg k h)
  have o := mul_le_mul_of_nonneg_left w.2 (mul_nonneg k h)
  have e : 2*t*(c*x/a)*(b*a) = 2*t*c*x*b := by field_simp; ring
  rw [neg_mul,e]
  constructor <;> linarith only [r,l,m,n,o]

variable {P : Programme} {X : Xi.Auxiliary P} {f g : GoT.Test}

theorem relative_pair (t : Profiles X.d f g) (u : f ≠ 0) (v : g ≠ 0) {q : ℝ} (h : 0 < q) :
    ∀ᶠ N in atTop, ∀ i : ℕ, 2*X.d ≤ P.tr.side i → P.tr.β i N ≤ (X.size N:ℝ)^2 →
    ∀ m : ℝ, 0 ≤ m → m ≤ smallMass (X.size N) →
      ‖massivePair X i N f g m - X.pair i N f g‖ ≤
        2*q^((X.size N)^4) * (X.pair i N f g).re := by
  filter_upwards [vacuum_relative X h,numerator_relative t u v h] with N e k
  intro i a b m p r
  have s := r.trans (mass_interval _).2
  rw [massive_ratio t a N p s,pair_value N (aligned_pair X a) t,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re]
  exact ratio_shift (total_nonnegative i N t) (MagneticVacuum.original_pos X i N)
    (vacuum_order (X.lattice N) _ le_rfl p s) (scale_pos X _ _).le (by positivity)
    (k i a b m p r) (e i b m p r)

end ExactContacts.Marked
