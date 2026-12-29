import XuGap.WindowCosts

/-!
# Varying the microscopic law at fixed source degree

All microscopic types can change with the cutoff. The signed packet and
the absolutely summed designated heights use the same density, height
grid and whole uncut gauge configuration.
-/

noncomputable section
open MeasureTheory Filter Topology
namespace XuGap.Measured.Window

structure Stage (R : Type) [NormedField R] (d : ℕ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  I : Type
  E : Type
  [group : AddCommGroup E]
  [module : Module R E]
  H : Type
  D : Ω → Reading I R E
  S : Ω → Display I H R
  l : List I
  length : l.length = d
  M : ℝ
  K : ℝ
  δ : ℝ
  err : Ω → ℝ
  env : Ω → ℝ

attribute [local instance] Stage.space Stage.group Stage.module

variable {R : Type} [NormedField R] {d r : ℕ}

def Stage.errorCost (s : Stage R d) := ∫ z, s.err z ∂s.μ
def Stage.envelopeCost (s : Stage R d) := ∫ z, s.env z ∂s.μ
def Stage.difference (s : Stage R d) := remainder s.D s.S s.l
def Stage.discrepancy (s : Stage R d) := ∫ z, ‖s.difference z‖ ∂s.μ
def Stage.high (s : Stage R d) (p : Fin r → s.I × s.I) (z : s.Ω) :=
  heights (s.S z) p ((s.D z).low (s.S z) s.l)
def Stage.totalHigh (s : Stage R d) (p : Fin r → s.I × s.I) := ∫ z, s.high p z ∂s.μ

structure Stage.Valid (s : Stage R d) : Prop where
  large : 1 ≤ s.M
  pos : 0 ≤ s.δ
  size : s.δ ≤ 1
  measurable : AEStronglyMeasurable s.difference s.μ
  error : Integrable s.err s.μ
  envelope : Integrable s.env s.μ
  budgets : ∀ᵐ z ∂s.μ, 0 ≤ s.err z ∧ (s.S z).Bounds s.M (s.err z) s.δ ∧
    (s.D z).envelope s.l s.K (s.env z)

theorem Stage.cost {s : Stage R d} (h : s.Valid) :
    Integrable s.difference s.μ ∧ s.discrepancy ≤
      expense d s.M s.K * s.errorCost + small d s.δ * s.envelopeCost := by
  have hc := integrated_reduction s.D s.S s.l h.large h.pos h.size h.measurable h.error
    h.envelope h.budgets
  rw [s.length] at hc
  exact hc

theorem Stage.marked_cost {s : Stage R d} (h : s.Valid) (p : Fin r → s.I × s.I)
    (hp : AEStronglyMeasurable (s.high p) s.μ) :
    Integrable (s.high p) s.μ ∧ s.totalHigh p ≤
      markedExpense r d s.M s.K s.δ * s.errorCost + markedSmall r d s.δ * s.envelopeCost := by
  have hc := integrated_grouped s.D s.S p s.l h.large h.pos h.size hp h.error
    h.envelope h.budgets
  rw [s.length, Fintype.card_fin] at hc
  exact hc

theorem Stage.nonneg (s : Stage R d) : 0 ≤ s.discrepancy :=
  integral_nonneg fun _ => norm_nonneg _

theorem Stage.marked_nonneg (s : Stage R d) (p : Fin r → s.I × s.I) : 0 ≤ s.totalHigh p :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- Input estimates at the cutoff. No limiting statement about the
windowed observable is required here. -/
structure Passage (θ : ℝ) (s : ℕ → Stage R d) : Prop where
  exponent : 0 < θ
  eventually_valid : ∀ᶠ n in atTop, (s n).Valid
  entries : Controlled θ (fun n => (s n).M)
  crude : Controlled θ (fun n => (s n).K)
  variation : Rapid θ (fun n => (s n).errorCost)
  small : Tendsto (fun n => (s n).δ) atTop (𝓝 0)
  ordinary : ∃ C, ∀ᶠ n in atTop, |(s n).envelopeCost| ≤ C

variable {θ : ℝ} {s : ℕ → Stage R d}

theorem Passage.low (h : Passage θ s) :
    Tendsto (fun n => (s n).discrepancy) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := h.ordinary
  apply squeeze_zero' (Eventually.of_forall fun n => (s n).nonneg) _
    (total_cost_limit (expense_control h.exponent h.entries h.crude d)
      h.variation (small_limit h.small d) hC)
  exact h.eventually_valid.mono fun _ hn => (Stage.cost hn).2

theorem Passage.high (h : Passage θ s) (hr : 0 < r)
    (p : ∀ n, Fin r → (s n).I × (s n).I)
    (hp : ∀ᶠ n in atTop, AEStronglyMeasurable ((s n).high (p n)) (s n).μ) :
    Tendsto (fun n => (s n).totalHigh (p n)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := h.ordinary
  have hd : Controlled θ (fun n => (s n).δ) :=
    controlled_bounded h.exponent (C := 1) (h.eventually_valid.mono fun _ hn =>
      (abs_of_nonneg hn.pos).trans_le hn.size)
  apply squeeze_zero' (Eventually.of_forall fun n => (s n).marked_nonneg (p n)) _
    (total_cost_limit (marked_control h.exponent h.entries h.crude hd r d)
      h.variation (marked_small_limit h.small hr d) hC)
  exact (h.eventually_valid.and hp).mono fun n hn => (Stage.marked_cost hn.1 (p n) hn.2).2

#print axioms XuGap.Measured.Window.Stage
#print axioms XuGap.Measured.Window.Stage.errorCost
#print axioms XuGap.Measured.Window.Stage.envelopeCost
#print axioms XuGap.Measured.Window.Stage.difference
#print axioms XuGap.Measured.Window.Stage.discrepancy
#print axioms XuGap.Measured.Window.Stage.high
#print axioms XuGap.Measured.Window.Stage.totalHigh
#print axioms XuGap.Measured.Window.Stage.Valid
#print axioms XuGap.Measured.Window.Stage.cost
#print axioms XuGap.Measured.Window.Stage.marked_cost
#print axioms XuGap.Measured.Window.Stage.nonneg
#print axioms XuGap.Measured.Window.Stage.marked_nonneg
#print axioms XuGap.Measured.Window.Passage
#print axioms XuGap.Measured.Window.Passage.low
#print axioms XuGap.Measured.Window.Passage.high

end XuGap.Measured.Window
