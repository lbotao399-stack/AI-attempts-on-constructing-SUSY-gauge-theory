import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
namespace FarShiftSparseAttachment
open scoped BigOperators

/-- Finite recurrence for one marked insertion in an ordered power.
The unrooted and rooted envelopes are charged separately. -/
theorem marked_power (a b d : ℝ) (ha : 0≤a) (hab : a≤b) (hd : 0≤d)
    (U V : ℕ→ℝ) (hu0 : U 0 ≤ 1) (hv0 : V 0 ≤ 0)
    (hu : ∀ n, U (n+1) ≤ a*U n)
    (hv : ∀ n, V (n+1) ≤ a*V n+d*U n) :
    ∀ n : ℕ, U n≤b^n ∧ V (n+1)≤(n+1:ℝ)*b^n*d := by
  have hb : 0≤b := ha.trans hab
  have Ubound : ∀ n : ℕ, U n ≤ b^n := by
    intro n
    induction n with
    | zero => simpa using hu0
    | succ n ih =>
      calc
        U (n+1) ≤ a*U n := hu n
        _ ≤ a*b^n := mul_le_mul_of_nonneg_left ih ha
        _ ≤ b*b^n := mul_le_mul_of_nonneg_right hab (pow_nonneg hb _)
        _ = b^(n+1) := by rw [pow_succ']
  intro n
  refine ⟨Ubound n, ?_⟩
  induction n with
  | zero =>
      calc
        V (0+1) ≤ a*V 0+d*U 0 := hv 0
        _ ≤ a*0+d*1 := add_le_add (mul_le_mul_of_nonneg_left hv0 ha) (mul_le_mul_of_nonneg_left hu0 hd)
        _ = _ := by norm_num
  | succ n ih =>
      have hN : (0:ℝ) ≤ (n+1:ℝ) := by positivity
      have hprod : 0≤(n+1:ℝ)*b^n*d := mul_nonneg (mul_nonneg hN (pow_nonneg hb n)) hd
      calc
        V (n+1+1) ≤ a*V (n+1)+d*U (n+1) := hv (n+1)
        _ ≤ a*((n+1:ℝ)*b^n*d)+d*b^(n+1) := add_le_add (mul_le_mul_of_nonneg_left ih ha) (mul_le_mul_of_nonneg_left (Ubound (n+1)) hd)
        _ ≤ b*((n+1:ℝ)*b^n*d)+d*b^(n+1) := add_le_add (mul_le_mul_of_nonneg_right hab hprod) le_rfl
        _ = _ := by push_cast; rw [pow_succ]; ring

/-- Simplex marked occurrence cancellation m/m! = 1/(m−1)!.
This supports both Duhamel and exp(Mayer exponent) rooted sums. -/
theorem marked_factorial (n : ℕ) :
    (n+1:ℝ)/(Nat.factorial (n+1):ℝ) = 1/(Nat.factorial n:ℝ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h1 : (n:ℝ)+1 ≠ 0 := by positivity
  have h2 : (Nat.factorial n:ℝ) ≠ 0 := by positivity
  field_simp

/-- Matrix/box incidence price: one true link can occur in at most H
weighted box rosters. Overlap does not require distinct boxes. -/
theorem collar_incidence {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : ι → ℝ) (inc : κ → ι → ℝ) (H : ℝ)
    (hb : ∀ i, 0≤b i) (h : ∀ i, ∑ a, inc a i ≤ H) :
    (∑ a, ∑ i, inc a i*b i) ≤ H*(∑ i,b i) := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  calc
    _ ≤ ∑ i, H*b i := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (h i) (hb i))
    _ = _ := by rw [Finset.mul_sum]

/-- The weighted unrooted gate, not merely an operator norm gate, permits
one e factor in a rooted Mayer price. -/
theorem weighted_mayer (U B : ℝ) (hU : U≤1) (hB : 0≤B) :
    B*Real.exp U ≤ B*Real.exp 1 :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hU) hB

/-- A marked grouped power is no more than s/r times the whole power. -/
theorem marked_group_rescale (r d : ℝ) (s n : ℕ) (hr : 0<r) (hd : 0≤d)
    (hn : n+1≤s) :
    (n+1:ℝ)*r^n*d ≤ ((s:ℝ)*d/r)*r^(n+1) := by
  have h : (n+1:ℝ)≤s := by exact_mod_cast hn
  calc
    _ ≤ (s:ℝ)*r^n*d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (pow_nonneg hr.le _)) hd
    _ = _ := by rw [pow_succ]; field_simp

#print axioms marked_power
#print axioms marked_factorial
#print axioms collar_incidence
#print axioms weighted_mayer
#print axioms marked_group_rescale
end FarShiftSparseAttachment
