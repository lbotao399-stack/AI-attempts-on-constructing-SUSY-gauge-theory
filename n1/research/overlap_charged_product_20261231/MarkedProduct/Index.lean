import MarkedProduct.Harmonic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.GCongr

/-! The actual level is determined by the placement of the physical radius between two adjacent mesh lengths. All grids of positive log step work. -/

noncomputable section

open Filter Topology Set Function

namespace MarkedProduct

def tier (a h L : ℝ) (m : ℕ) : ℕ := ⌊(Real.log a + h * m) / Real.log L⌋₊

def spacing (a L : ℝ) (q : ℕ) : ℝ := a / L^q

variable {a h L : ℝ}

theorem linear_late (p : 0 < h) (x : ℝ) :
    ∀ᶠ m : ℕ in atTop, x ≤ Real.log a + h * m := by
  obtain ⟨m,t⟩ := exists_nat_gt ((x - Real.log a)/h)
  refine (eventually_ge_atTop m).mono fun n v => ?_
  have f := (div_lt_iff₀ p).mp (t.trans_le (Nat.cast_le.mpr v))
  linarith only [f]

theorem placement (p : 0 < a) (r : 0 < h) (t : 1 < L) :
    ∀ᶠ m : ℕ in atTop, spacing a L (tier a h L m + 1) < Real.exp (h * -(m:ℝ)) ∧
      Real.exp (h * -(m:ℝ)) ≤ spacing a L (tier a h L m) := by
  have b := Real.log_pos t
  have l := zero_lt_one.trans t
  filter_upwards [linear_late (a := a) r 0] with m e
  have u : (tier a h L m : ℝ) * Real.log L ≤ Real.log a + h * m :=
    (le_div_iff₀ b).mp (Nat.floor_le (div_nonneg e b.le))
  have w : Real.log a + h * m < ((tier a h L m : ℝ)+1)*Real.log L :=
    (div_lt_iff₀ b).mp (Nat.lt_floor_add_one _)
  have s : ∀ q, 0 < spacing a L q := fun q => div_pos p (pow_pos l q)
  have j : ∀ q, Real.log (spacing a L q) = Real.log a - (q:ℝ)*Real.log L := fun q => by
    rw [spacing, Real.log_div p.ne' (pow_pos l q).ne', Real.log_pow]
  rw [← Real.log_lt_log_iff (s _) (Real.exp_pos _),
    ← Real.log_le_log_iff (Real.exp_pos _) (s _), Real.log_exp, j, j, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [u,w]

theorem tier_large (a : ℝ) (r : 0 < h) (t : 1 < L) :
    Tendsto (fun m => len (tier a h L m)) atTop atTop := by
  apply tendsto_atTop.2
  intro x
  filter_upwards [linear_late (a := a) r (x * Real.log L)] with m e
  exact ((le_div_iff₀ (Real.log_pos t)).mpr e).trans (Nat.lt_floor_add_one _).le

theorem tier_linear (a : ℝ) (r : 0 < h) (t : 1 < L) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ m : ℕ in atTop, len (tier a h L m) ≤ B * len m := by
  let B := (|Real.log a| + h) / Real.log L
  have p := Real.log_pos t
  have e : 0 < B := by unfold B; positivity
  refine ⟨B+1,by positivity,?_⟩
  filter_upwards [linear_late (a := a) r 0] with m u
  have f : (tier a h L m : ℝ) ≤ (Real.log a + h*m) / Real.log L :=
    Nat.floor_le (div_nonneg u p.le)
  have w : (Real.log a + h*m) / Real.log L ≤ B * len m := by
    unfold B
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ p.le
    unfold len
    linarith only [le_abs_self (Real.log a),mul_nonneg (abs_nonneg (Real.log a))
      (Nat.cast_nonneg (α := ℝ) m),r]
  change (tier a h L m : ℝ) + 1 ≤ _
  rw [add_mul,one_mul]
  exact add_le_add (f.trans w) (len_min _)

end MarkedProduct

#print axioms MarkedProduct.linear_late
#print axioms MarkedProduct.placement
#print axioms MarkedProduct.tier_large
#print axioms MarkedProduct.tier_linear
