import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Finite reductions for deterministic flag restriction and native short-run
   fee. Physical source dictionary, raw lattice path bounds and matrix
   coefficient suprema are source-pinned analytic inputs. -/
namespace DeterministicFlagCommonGate
open scoped BigOperators

/-- The same original monomial receives the same mask, regardless of the
    producing diagram; disjoint monomial multiplication preserves it. -/
theorem mask_union {ι : Type*} [DecidableEq ι] (S T : Finset ι)
    (g : ι → ℝ) (h : Disjoint S T) :
    (∏ i ∈ S ∪ T, g i) = (∏ i ∈ S, g i)*(∏ i ∈ T,g i) :=
  Finset.prod_union h

/-- Exact two-endpoint partition; every omitted nonzero pair has a bad
    endpoint for Boolean zero/one gauges. -/
theorem bad_pair (g h a : ℝ) (hg : g=0 ∨ g=1) (hh : h=0 ∨ h=1)
    (hnz : a-g*h*a ≠ 0) : g=0 ∨ h=0 := by
  rcases hg with hg|hg
  · exact Or.inl hg
  rcases hh with hh|hh
  · exact Or.inr hh
  exfalso
  apply hnz
  simp [hg,hh]

/-- The exponential setup fee for r+1 short runs equals one global setup
    and one extra fee for each tail. -/
theorem setup_fee (w : ℝ) (r : ℕ) :
    Real.exp w ^ (r+1) = Real.exp w * Real.exp w ^ r := by
  rw [pow_succ]
  ring

/-- Integer sampling: the last previous anchor is within h steps.
    Full geometric triangle then gives cover radius a+h. -/
theorem sampled_anchor (i h a B : ℕ) (hh : 0<h) (ha : a+h≤B) :
    (i/h)*h ≤ i ∧ a+(i-(i/h)*h)≤B := by
  have he : i%h+h*(i/h)=i := Nat.mod_add_div i h
  have hm : i%h<h := Nat.mod_lt i hh
  rw [Nat.mul_comm h (i/h)] at he
  omega

/-- Number of maximal short runs is at most tails+1. The first argument
    records whether the preceding position was a tail (or the start). -/
def runs : Bool → List Bool → ℕ
  | _, [] => 0
  | prev, b::bs => (if prev && !b then 1 else 0) + runs b bs
def tails : List Bool → ℕ
  | [] => 0
  | b::bs => (if b then 1 else 0) + tails bs

theorem runs_le (prev : Bool) (bs : List Bool) :
    runs prev bs ≤ tails bs + (if prev then 1 else 0) := by
  induction bs generalizing prev with
  | nil => simp [runs,tails]
  | cons b bs ih =>
    cases prev <;> cases b <;> simp [runs,tails] at *
    all_goals omega

/-- Strict gap after late short-step reserve and a separate small tail. -/
theorem strict_gate (δ qs qt : ℝ) (hδ : 0<δ)
    (hs : qs≤1-δ/4) (ht : qt≤δ/8) :
    qs+qt≤1-δ/8 ∧ qs+qt<1 := by
  constructor <;> linarith

/-- Root marking recurrence for n mixed factors with a common
    endpoint row envelope. -/
theorem root_step (q b : ℝ) (n : ℕ) :
    (n:ℝ)*b*q^n + b*q^n = (n+1:ℝ)*b*q^n := by ring

/-- Abstract two-type product sum/mark. The recurrence preserves the
    exact polynomial n b q^(n-1), including the n=1 case. -/
theorem marked_step (q b : ℝ) (n : ℕ) :
    ((n+1:ℝ)*b*q^n)*q + b*q^(n+1) =
      (n+2:ℝ)*b*q^(n+1) := by
  rw [pow_succ]
  ring

/-- A fixed grouped power can clear a single final scalar-entry
    conversion and setup fee even if the single-letter native test fails. -/
theorem power_gate (q C : ℝ) (hq0 : 0≤q) (hq1 : q<1) :
    ∃ m : ℕ, C*q^m<1 := by
  have hq : |q|<1 := by rwa [abs_of_nonneg hq0]
  have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq
  have hc : Filter.Tendsto (fun _ : ℕ => C) Filter.atTop (nhds C) := tendsto_const_nhds
  have h := hc.mul hp
  rw [mul_zero] at h
  have hh := h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  exact hh.exists

/-- Fixed ordered mark census polynomial can be absorbed by a genuine
    independent exponential length reserve. -/
theorem length_reserve (L ξ : ℝ) (k : ℕ) (hL : 0≤L) (hξ : 0<ξ) :
    L^k ≤ (k.factorial:ℝ) * ξ^(- (k:ℤ)) * Real.exp (ξ*L) := by
  have hf : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h := Real.pow_div_factorial_le_exp (ξ*L) (mul_nonneg hξ.le hL) k
  have hh := (div_le_iff₀ hf).1 h
  rw [mul_pow] at hh
  have hp : 0<ξ^k := pow_pos hξ k
  have hhh : L^k ≤ ((k.factorial:ℝ)*Real.exp (ξ*L))/(ξ^k) :=
    (le_div_iff₀ hp).2 (by simpa only [mul_comm] using hh)
  rw [zpow_neg, zpow_natCast]
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hhh

#print axioms mask_union
#print axioms bad_pair
#print axioms setup_fee
#print axioms sampled_anchor
#print axioms runs_le
#print axioms strict_gate
#print axioms root_step
#print axioms marked_step
#print axioms power_gate
#print axioms length_reserve
end DeterministicFlagCommonGate
