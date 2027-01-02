import ExactContacts.VacuumEntropy

/-!
# Cutoff dependence on the original trajectory
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable {P : Programme} (X : Xi.Auxiliary P)

theorem running_ceiling (i : ℕ) :
    ∀ᶠ N in atTop, P.tr.β i N ≤ (X.size N:ℝ)^2 := by
  have u := X.d_pos
  have v : 3 / Real.pi^2 < 1 := (div_lt_one (by positivity)).mpr
    (by nlinarith only [Real.pi_gt_three])
  filter_upwards [(P.tr.β_run i).eventually_le_const v,
    P.tr.a_lim.eventually_lt_const (show (0:ℝ) < 1 by norm_num),
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (size_tends X)).eventually_ge_atTop
      (1/X.d)] with N b e h
  have a := P.tr.a_pos N
  have y := Real.log_pos ((one_lt_div a).mpr e)
  have w : 1/P.tr.a N = (X.size N:ℝ) * (1/X.d) := by
    rw [mul_one_div,div_eq_div_iff a.ne' u.ne',one_mul]
    exact (X.lattice_side N).symm
  refine ((div_le_iff₀ y).mp b).trans ?_
  rw [one_mul]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [w,sq]
  exact le_trans (sub_le_self _ zero_le_one) (mul_le_mul_of_nonneg_left h (by positivity))

theorem power_constant {c : ℝ} (p : 0 < c) {k : ℕ} (u : 0 < k) :
    min 1 c ^ k ≤ c :=
  (pow_le_of_le_one (le_min zero_le_one p.le) (min_le_left _ _) u.ne').trans (min_le_right _ _)

theorem absorb_cube {c : ℝ} (p : 0 < c) :
    (min 1 c * (1/2)^3)^(n^4) ≤ c * (n:ℝ)⁻¹^3 := by
  have a : (n:ℝ) ≤ (2:ℝ)^(n^4) := by
    exact_mod_cast (Nat.le_self_pow (n:=4) (by decide) n).trans Nat.lt_two_pow_self.le
  have e : ((1/2:ℝ)^3)^(n^4) ≤ (n:ℝ)⁻¹^3 := by
    rw [←pow_mul,mul_comm 3,pow_mul,one_div,inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀
      (show 0 < (n:ℝ) by exact_mod_cast NeZero.pos n) a) _
  rw [mul_pow]
  exact mul_le_mul (power_constant p (pow_pos (NeZero.pos n) _)) e (by positivity) p.le

theorem vacuum_base :
    ∃ c : ℝ, 0 < c ∧ ∃ L : ℕ, ∀ b : Geometry, L ≤ b.n →
      ∀ β : ℝ, 0 ≤ β → β ≤ (b.n:ℝ)^2 →
      Real.exp β^(6*b.n^4) * (c*(b.n:ℝ)⁻¹^9)^(b.n^4) ≤
        (Magnetic.vacuum b.n β 0).re := by
  obtain ⟨c,h,d,z,L,a⟩ := vacuum_entropy 1
  refine ⟨(min 1 c * (1/2)^3)*d,by positivity,L,fun b t β p e => ?_⟩
  rw [mul_assoc _ d,mul_pow (min 1 c * _),←mul_assoc]
  refine le_trans ?_ (a b t β p (by simpa using e))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (absorb_cube h) (by positivity)) (by positivity)

end ExactContacts.Marked
