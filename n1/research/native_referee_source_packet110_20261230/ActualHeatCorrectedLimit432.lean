import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-! A telescoping estimate that does not assume the two steps commute. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A : Type} [NormedRing A] [NormOneClass A]


theorem power_bound {P Q : A} {b : ℝ} (hb : 1 ≤ b) (hp : ‖P‖ ≤ b) (hq : ‖Q‖ ≤ b)
    (m : ℕ) : ‖P ^ m - Q ^ m‖ ≤ b ^ m * (m : ℝ) * ‖P - Q‖ := by
  have hn : 0 ≤ b := zero_le_one.trans hb
  induction m with
  | zero => simp
  | succ m ih =>
    have hu : ‖Q ^ m‖ ≤ b ^ m :=
      (norm_pow_le Q m).trans (pow_le_pow_left₀ (norm_nonneg _) hq m)
    have E : P ^ (m+1) - Q ^ (m+1) = (P - Q) * Q ^ m + P * (P ^ m - Q ^ m) := by
      rw [pow_succ',pow_succ',sub_mul,mul_sub]
      abel
    rw [E]
    calc
      _ ≤ ‖P - Q‖ * ‖Q ^ m‖ + ‖P‖ * ‖P ^ m - Q ^ m‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ‖P - Q‖ * (b ^ m * b) + b * (b ^ m * (m : ℝ) * ‖P - Q‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (hu.trans
          (le_mul_of_one_le_right (pow_nonneg hn m) hb)) (norm_nonneg _))
          (mul_le_mul hp ih (norm_nonneg _) hn)
      _ = _ := by push_cast; ring

#print axioms TwistedVacuum.power_bound

end TwistedVacuum
end

/-! A common bound for small steps whose rescaled increments converge. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A : Type} [NormedRing A] [NormOneClass A]
variable [NormedAlgebra ℝ A] [CompleteSpace A]


def speed (P : ℕ → A) (n : ℕ) : A := (n : ℝ) • (P n - 1)

omit [CompleteSpace A] in
theorem eventual_bound {P : ℕ → A} {B : A} (h : Tendsto (speed P) atTop (𝓝 B)) :
    ∀ᶠ n in atTop, ‖P n‖ ≤ Real.exp ((‖B‖ + 1) / (n : ℝ)) := by
  filter_upwards [h.norm.eventually (gt_mem_nhds (lt_add_one ‖B‖)),
    eventually_gt_atTop (0 : ℕ)] with n hn hp
  have hp' : (0 : ℝ) < n := by exact_mod_cast hp
  simp only [speed,norm_smul,Real.norm_of_nonneg hp'.le] at hn
  have h₁ : ‖P n - 1‖ ≤ (‖B‖ + 1) / (n : ℝ) := (le_div_iff₀ hp').mpr (by rw [mul_comm]; exact hn.le)
  apply le_trans _ (Real.add_one_le_exp _)
  calc
    ‖P n‖ = ‖P n - 1 + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖P n - 1‖ + ‖(1 : A)‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_one]; exact add_le_add h₁ le_rfl

#print axioms TwistedVacuum.speed
#print axioms TwistedVacuum.eventual_bound

end TwistedVacuum
end

/-! The same infinitesimal increment gives asymptotically equal powers. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A : Type} [NormedRing A] [NormOneClass A]
variable [NormedAlgebra ℝ A]


theorem bounded_power {P Q : ℕ → A} {B : A} (hP : Tendsto (speed P) atTop (𝓝 B))
    (hQ : Tendsto (speed Q) atTop (𝓝 B)) :
    ∀ᶠ n in atTop, ‖P n ^ n - Q n ^ n‖ ≤ Real.exp (‖B‖ + 1) * ‖speed P n - speed Q n‖ := by
  filter_upwards [eventual_bound hP, eventual_bound hQ, eventually_gt_atTop (0 : ℕ)]
    with n hp hq hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 1 ≤ Real.exp ((‖B‖ + 1) / (n : ℝ)) := Real.one_le_exp (by positivity)
  have h := power_bound hb hp hq n
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn'.ne'] at h
  unfold speed
  rw [← smul_sub, sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg hn'.le, ← mul_assoc]
  exact h

theorem same_powers {P Q : ℕ → A} {B : A} (hP : Tendsto (speed P) atTop (𝓝 B))
    (hQ : Tendsto (speed Q) atTop (𝓝 B)) :
    Tendsto (fun n => P n ^ n - Q n ^ n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (hP.sub hQ).norm.const_mul (Real.exp (‖B‖ + 1))
  rw [sub_self,norm_zero,mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h (Eventually.of_forall fun _ => norm_nonneg _) (bounded_power hP hQ)

#print axioms TwistedVacuum.bounded_power
#print axioms TwistedVacuum.same_powers

end TwistedVacuum
end

/-! Identification of the limiting power with the norm-convergent operator exponential. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A : Type} [NormedRing A] [NormOneClass A]
variable [NormedAlgebra ℝ A] [CompleteSpace A]


def exactStep (B : A) (n : ℕ) : A := NormedSpace.exp ((n : ℝ)⁻¹ • B)

omit [NormOneClass A] in
theorem step_limit (B : A) : Tendsto (speed (exactStep B)) atTop (𝓝 B) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact inv_ne_zero (by positivity)
  have e := (hasDerivAt_exp_smul_const B (0 : ℝ)).tendsto_slope_zero.comp h
  change Tendsto (fun n : ℕ => (n:ℝ) • (NormedSpace.exp ((n:ℝ)⁻¹ • B)-1)) atTop (𝓝 B)
  simpa only [Function.comp_def,inv_inv,zero_add,zero_smul,
    NormedSpace.exp_zero,one_mul] using e

omit [NormOneClass A] in
theorem exact_power (B : A) {n : ℕ} (hn : 0 < n) : exactStep B n ^ n = NormedSpace.exp B := by
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  unfold exactStep
  rw [← NormedSpace.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    mul_inv_cancel₀ (by positivity),one_smul]

theorem generated {P : ℕ → A} {B : A} (h : Tendsto (speed P) atTop (𝓝 B)) :
    Tendsto (fun n => P n ^ n) atTop (𝓝 (NormedSpace.exp B)) := by
  have e : Tendsto (fun n => exactStep B n ^ n) atTop (𝓝 (NormedSpace.exp B)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (exact_power _ hn).symm
  simpa only [zero_add,sub_add_cancel] using (same_powers h (step_limit B)).add e

#print axioms TwistedVacuum.exactStep
#print axioms TwistedVacuum.step_limit
#print axioms TwistedVacuum.exact_power
#print axioms TwistedVacuum.generated

end TwistedVacuum
end

/-! A quadratic correction is allowed in the product formula. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A : Type} [NormedRing A] [NormOneClass A]
variable [NormedAlgebra ℝ A] [CompleteSpace A]


def corrected (B C : A) (n : ℕ) : A :=
  1 + (n : ℝ)⁻¹ • (B + (n : ℝ)⁻¹ • C)

theorem corrected_limit (B C : A) :
    Tendsto (fun n => corrected B C n ^ n) atTop (𝓝 (NormedSpace.exp B)) := by
  apply generated
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => B + (n : ℝ)⁻¹ • C) atTop (𝓝 B) := by
    simpa only [zero_smul,add_zero] using (ht.smul_const C).const_add B
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [speed,corrected,add_sub_cancel_left,smul_smul,mul_inv_cancel₀
    (show (n : ℝ) ≠ 0 by positivity),one_smul]

#print axioms TwistedVacuum.corrected
#print axioms TwistedVacuum.corrected_limit

end TwistedVacuum
end
