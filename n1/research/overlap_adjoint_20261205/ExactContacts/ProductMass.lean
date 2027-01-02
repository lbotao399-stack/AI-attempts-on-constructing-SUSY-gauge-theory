import ExactContacts.ProductTail
import ExactContacts.CommonShell

/-!
# A single small-product threshold for any source bounded by an exponential multiple of the bare law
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
variable {q H c : ℝ}

def charged_set (d m : ℕ) (q H c L : ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n], 2*m+1 < n →
    ∀ β : ℝ, 1 ≤ β → β ≤ (n:ℝ)^2 → ∀ r : ℝ, 0 < r →
    ∀ (x : Site n) (F : Site n → Config n → ℂ), localFamily d m β r x F →
    ∀ (P : Bool) (A : ℝ), scale n β * c^(n^4) ≤ A →
    ∀ W : Config n → ℝ, Integrable W (linkMeasure n) →
      (∀ U, W U ≤ H^(n^4) * bare P β U) →
      (∫ U in thin P F r L, W U ∂linkMeasure n) ≤ q^(n^4) * A

theorem product_mass (d m : ℕ) (p : 0 < q) (u : 0 < H) (v : 0 < c) :
    ∃ L : ℝ, 1 ≤ L ∧ charged_set d m q H c L := by
  obtain ⟨B,b,t⟩ := product_rare d m
  have s := fraction_pos d m
  let L := max 1 (B/(q*c/H)/fraction d m)
  have a : Real.exp (-(fraction d m * L))*B ≤ q*c/H := by
    have j : B/(q*c/H) ≤ fraction d m * L := (div_le_iff₀' s).mp (le_max_right _ _)
    rw [Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _),mul_comm]
    exact (div_le_iff₀ (by positivity)).mp
      (j.trans (by linarith only [Real.add_one_le_exp (fraction d m * L)]))
  refine ⟨L,le_max_left _ _,?_⟩
  intro n _ e β g k r x y F h P A z W i w
  exact absolute_payment P p u z ((t n e β g k r x y F h P L).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a _)
      (scale_pos _ (zero_le_one.trans g)).le)) i.integrableOn w

end ExactContacts.Fluctuation
