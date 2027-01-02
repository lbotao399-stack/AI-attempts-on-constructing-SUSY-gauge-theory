import ExactContacts.PackIntegral

/-!
# Converting the averaged packing estimate into a single integral inequality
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

theorem full_integral [NeZero J] (P : Bool) {G : Site n → Config n → ℝ}
    (w : Apart s T) (h : ∀ x, Continuous (G x))
    (g : ∀ x U V, (∀ l ∈ s, U l = V l) → G x U = G x V)
    (a : ∀ x U, avg (fun i : Choices n J =>
      Real.exp (G x (randomize (Real.sqrt (β+1)) U U s i))) ≤ C)
    (c : 1 ≤ C) (p : 0 ≤ β) (k : β ≤ (n:ℝ)^2)
    {f : Config n → ℝ} (v : ∀ U, 0 ≤ f U)
    (b : ∀ U, f U ≤ Real.exp ((n:ℝ)^4 + β/2 * deficit P U) *
      avg (fun y => Real.exp (patchSum G (slidePack T y) (periodic P U)))) :
    (∫ U, f U * bare P β U ∂linkMeasure n) ≤ scale n β * (bulkPrice C)^(n^4) := by
  let D := Real.exp ((n:ℝ)^4) * Real.exp (β/2)^(6*n^4)
  let H := fun y (U : Config n) =>
    D * (Real.exp (patchSum G (slidePack T y) (periodic P U)) * bare P (β-β/2) U)
  have j (y : Site n) : Continuous (H y) :=
    continuous_const.mul ((((patch_cont h _).comp (periodic_cont P)).rexp).mul (bare_continuous _ _))
  have i := (avg_continuous H j).integrable_of_hasCompactSupport
    (μ:=linkMeasure n) (HasCompactSupport.of_compactSpace _)
  apply (integral_mono_of_nonneg (.of_forall (fun U => mul_nonneg (v U) (bare_nonneg P β U)))
    i (.of_forall ?_)).trans
  · rw [avg_integral H j]
    refine (avg_mono (g:=fun _ => scale n β * bulkPrice C ^ (n^4)) ?_).trans_eq (avg_const _)
    intro y
    unfold H
    rw [integral_const_mul]
    exact shifted_integral P w h g a c p k y
  intro U
  apply (mul_le_mul_of_nonneg_right (b U) (bare_nonneg P β U)).trans_eq
  rw [mul_right_comm,Real.exp_add,mul_assoc (Real.exp _),bare_shift,←avg_constant]
  apply congrArg avg
  funext y
  dsimp only [H,D]
  ring

end ExactContacts.Fluctuation
