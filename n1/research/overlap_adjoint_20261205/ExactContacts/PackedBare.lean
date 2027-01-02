import ExactContacts.FluxAverage

/-!
# At half coupling the trial envelope still fits the original comparison scale
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open Curvature
attribute [local instance] Radial.linkProb
variable {C : ℝ} {T : Finset (Site n)} {s : Finset (Link n)}

theorem warm_scale (n : ℕ) [NeZero n] (p : 0 ≤ β) :
    Real.exp (β/2)^(6*n^4) * scale n (β-β/2) ≤ scale n β * (2^12)^(n^4) := by
  have a : 0 < Real.sqrt (β-β/2+1) := Real.sqrt_pos.mpr (by linarith)
  have h : Real.sqrt (β+1) ≤ 2 * Real.sqrt (β-β/2+1) := by
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2),←Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have r : (Real.sqrt (β-β/2+1))⁻¹ ≤ 2*(Real.sqrt (β+1))⁻¹ := by
    rw [←one_div,←div_eq_mul_inv,div_le_div_iff₀ a (by positivity),one_mul]
    exact h
  rw [scale,scale,←mul_assoc,←mul_pow,←Real.exp_add,add_sub_cancel,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (pow_le_pow_left₀ (by positivity) r (9*n^4+3)).trans
  rw [mul_pow,mul_comm,←pow_mul]
  have z : 0 < n^4 := pow_pos (NeZero.pos n) _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

theorem packed_bare [NeZero J] (P : Bool) {G : Site n → Config n → ℝ}
    (w : Apart s T) (h : ∀ x, Continuous (G x))
    (g : ∀ x U V, (∀ l ∈ s, U l = V l) → G x U = G x V)
    (a : ∀ x U, avg (fun i : Choices n J =>
      Real.exp (G x (randomize (Real.sqrt (β+1)) U U s i))) ≤ C)
    (c : 1 ≤ C) (p : 0 ≤ β) (k : β ≤ (n:ℝ)^2) :
    (∫ U, Real.exp (patchSum G T (periodic P U)) * bare P (β-β/2) U ∂linkMeasure n) ≤
      C^(n^4) * (scale n (β-β/2) * overhead^(n^4)) := by
  let R := Real.sqrt (β+1)
  have v : 0 ≤ β-β/2 := by linarith
  have u : 1 ≤ R := Real.one_le_sqrt.mpr (by linarith : 1 ≤ β+1)
  have b (z : T → Choices n J) (l) :=
    (multiplier_bound s u z l).trans (div_le_div_of_nonneg_left (by norm_num)
      (by positivity : 0 < Real.sqrt (β-β/2+1)) (Real.sqrt_le_sqrt (by linarith : β-β/2+1 ≤ β+1)))
  refine (transfer_bare P (multiplier s R) v (Real.one_le_sqrt.mpr (by linarith))
    (Real.sq_sqrt (by positivity)) b (patch_cont h T).rexp (fun _ => (Real.exp_pos _).le)
    (patch_avg w g a c)).trans ?_
  exact mul_le_mul_of_nonneg_left (envelope_mass v (by linarith)) (by positivity)

end ExactContacts.Fluctuation
