import ExactContacts.PackedBare
import ExactContacts.PatchCharge

/-!
# One exponential bound for all translated packings on either bare gauge measure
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

def bulkPrice (C : ℝ) := Real.exp 1 * (2^12 * (C*overhead))

theorem bulk_one (c : 1 ≤ C) : 1 ≤ bulkPrice C :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num))
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_mul_of_one_le_of_one_le c overhead_pos))

theorem shifted_integral [NeZero J] (P : Bool) {G : Site n → Config n → ℝ}
    (w : Apart s T) (h : ∀ x, Continuous (G x))
    (g : ∀ x U V, (∀ l ∈ s, U l = V l) → G x U = G x V)
    (a : ∀ x U, avg (fun i : Choices n J =>
      Real.exp (G x (randomize (Real.sqrt (β+1)) U U s i))) ≤ C)
    (c : 1 ≤ C) (p : 0 ≤ β) (k : β ≤ (n:ℝ)^2) (y : Site n) :
    Real.exp ((n:ℝ)^4) * Real.exp (β/2)^(6*n^4) *
      (∫ U, Real.exp (patchSum G (slidePack T y) (periodic P U)) * bare P (β-β/2) U
        ∂linkMeasure n) ≤ scale n β * (bulkPrice C)^(n^4) := by
  refine (mul_le_mul_of_nonneg_left (packed_bare P (apart_slide w y) h g a c p k)
    (by positivity : 0 ≤ Real.exp ((n:ℝ)^4) * Real.exp (β/2)^(6*n^4))).trans ?_
  have d := zero_le_one.trans overhead_pos
  have v := mul_le_mul_of_nonneg_left (warm_scale n p)
    (by positivity : 0 ≤ (Real.exp 1 * C * overhead)^(n^4))
  have e : Real.exp ((n:ℝ)^4) = Real.exp 1^(n^4) := by
    rw [←Real.exp_nat_mul,mul_one,Nat.cast_pow]
  rw [e,bulkPrice]
  simp only [mul_pow] at v ⊢
  linarith only [v]

end ExactContacts.Fluctuation
