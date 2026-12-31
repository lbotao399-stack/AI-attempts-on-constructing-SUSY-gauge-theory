import ChargeLimit.JetAnalytic
import ChargeLimit.JetOrbit

/-! A Taylor radius bounded below by t / (2 exp 1) in
one real spatial gap. Positivity is needed on only one leg. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat.Jets
open Complex
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r c : ℝ}
variable {H P : D →ₗ[ℂ] D} {a : Three} {x y : D} {j k m n : ℕ}
variable {L : Submodule ℂ D}

lemma powers (ht : 0 < t) (n : ℕ) :
    (2*n/t)^n / (n.factorial:ℝ) ≤ (2*Real.exp 1/t)^n := by
  have hn : (n:ℝ)^n / (n.factorial:ℝ) ≤ Real.exp 1 ^ n := by
    simpa only [← Real.exp_nat_mul,mul_one] using
      (Real.pow_div_factorial_le_exp n (Nat.cast_nonneg _) n)
  rw [mul_div_right_comm,mul_div_right_comm (2:ℝ) (Real.exp 1),mul_pow,mul_pow,
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

namespace Motion
variable (b : Motion G S H P a)
include b

lemma factorial (q : Positive G S H P L) (hx : x ∈ L)
    (ht : 0 < t) (y : D) (C : Carrier G) :
    Bound (orbitEntry G S t a y x) (2*Real.exp 1/t) (‖C.eval y‖ * ‖C.eval x‖) := by
  intro n r
  refine (div_le_div_of_nonneg_right (b.estimate q hx ht y n r C)
    (Nat.cast_nonneg _)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (powers ht n) (by positivity)

theorem right (q : Positive G S H P L) (hx : x ∈ L)
    (ht : 0 < t) (y : D) (r : ℝ) : AnalyticAt ℝ (orbitEntry G S t a y x) r :=
  analytic (b.smooth ht x y) (b.factorial q hx ht y b.gram.carrier) (by positivity) r

theorem left (q : Positive G S H P L) (hx : x ∈ L)
    (ht : 0 < t) (y : D) (r : ℝ) : AnalyticAt ℝ (orbitEntry G S t a x y) r := by
  have h := (b.right q hx ht y (-r)).comp (analyticAt_id.fun_neg (𝕜 := ℝ) (x := r))
  have hu := (conjCLE.toContinuousLinearMap.analyticAt _).comp h
  apply hu.congr
  exact Eventually.of_forall fun z => by
    change star (G y (S t ((-z) • a) x)) = G x (S t (z • a) y)
    rw [neg_smul,b.shifts.swapped b.gram ht (z • a) y x]

end Motion
end ChargeLimit.Heat.Jets
