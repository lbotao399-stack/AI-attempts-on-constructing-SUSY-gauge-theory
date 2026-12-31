import ChargeLimit.TimePositive
import ChargeLimit.TimeSmooth
import ChargeLimit.TimeTrace

/-! Comparing a positive form to one fixed local trace.
The far part only has to admit one difference estimate. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}

variable {N : ℕ} {R : ℝ} {A : ℝ → ℝ → ℝ} {H : ℝ → ℝ}

/-- The value of the reflected form at zero never enters the estimate. -/
theorem split_bound {F : ℝ → ℝ} (p : Hankel f) (b : Tail f)
    (hn : 0 < n) (hh : 0 < h) (ht : h ≤ t)
    (hz : F 0 = 0) (hF : |Δ n h F 0| ≤ L)
    (hc : ∀ u ∈ Icc h (n*h), |f u-g u-F u| ≤ M) :
    f t ≤ predict n h g + (L + (2^n-1)*M) := by
  have he := predict_bound (n:=n) (f:=f-g-F) (M:=M) hh.le hc
  rw [predict_sub,predict_sub,show predict n h F = -Δ n h F 0 by simp [predict,hz]] at he
  linarith only [p.extrapolate b hn hh ht,(abs_le.mp he).2,(abs_le.mp hF).1]

/-- Numerical inputs at every window radius at least one. There is no
balance law at moving windows. The time stencil only visits positive dates. -/
structure Balance (n N : ℕ) (A : ℝ → ℝ → ℝ) (H : ℝ → ℝ) (L M : ℝ) : Prop where
  order : 3*N < 2*n
  positive : ∀ R, 1 ≤ R → Hankel (A R)
  tail : ∀ R, 1 ≤ R → Tail (A R)
  separate : ∀ R, 1 ≤ R → ∃ F : ℝ → ℝ, F 0 = 0 ∧
    ∀ h ∈ Ioc (0:ℝ) 1, |Δ n h F 0| ≤ L*R^3*h^n ∧
      ∀ u ∈ Icc h (n*h), |A R u-H u-F u| ≤ M*h⁻¹^N / R^2

namespace Balance
variable (a : Balance n N A H L M)
include a

lemma order_pos : 0 < n := by have := a.order; omega

theorem bound (hR : 1 ≤ R) (hh : h ∈ Ioc (0:ℝ) 1) (ht : h ≤ t) :
    A R t ≤ predict n h H + (L*R^3*h^n + (2^n-1)*(M*h⁻¹^N / R^2)) := by
  obtain ⟨F,hz,hf⟩ := a.separate R hR
  exact split_bound (a.positive R hR) (a.tail R hR) a.order_pos hh.1 ht hz
    (hf h hh).1 (hf h hh).2

end Balance
end ChargeLimit.VacuumSign
