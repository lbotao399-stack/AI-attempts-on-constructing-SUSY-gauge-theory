import ChargeLimit.PressureLimit

/-! The sign assumption concerns only convergent four-space limits
at bounded deficit. Its uniform consequence on fixed deficit sublevels
uses compactness in a real interval. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Selection
variable {a b x y d k V : ℝ} {r e : ℝ → ℝ}
variable {B : ℕ → ℕ → Box a b}
variable {A : ℕ → ℕ → ℝ → Prop} {η K M : ℝ}

def Box.price (B : Box a b) (η x : ℝ) := Real.exp (η * B.deficit x)

structure Deficit (B : ℕ → ℕ → Box a b) (A : ℕ → ℕ → ℝ → Prop) (η K M : ℝ) : Prop where
  positive : 0 < η
  cost : 0 < K
  bound : 0 ≤ M
  accepted : ∀ i l, ∀ᵐ x ∂volume.restrict (Ioc a b), A i l x
  energy : ∀ i l x, x ∈ Ioc a b → A i l x →
    |(B i l).energy x| ≤ K * (B i l).price η x
  integrable : ∀ i l, IntegrableOn (fun x => (B i l).price η x ^ 2) (Ioc a b)
  moment : ∀ i l, (∫ x in Ioc a b, (B i l).price η x ^ 2) ≤ M

def Sign (B : ℕ → ℕ → Box a b) (A : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ (i l : ℕ → ℕ) (x : ℕ → ℝ), StrictMono i →
    (∀ n, x n ∈ Ioc a b ∧ A (i n) (l n) (x n)) →
    (∃ R : ℝ, ∀ n, (B (i n) (l n)).deficit (x n) ≤ R) →
    ∀ c : ℝ, Tendsto (fun n => (B (i n) (l n)).energy (x n)) atTop (𝓝 c) → 0 ≤ c

namespace Deficit
variable (h : Deficit B A η K M)
include h

lemma cutoff (g : Sign B A) (R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ l x, x ∈ Ioc a b → A i l x →
      (B i l).deficit x ≤ R → -ε ≤ (B i l).energy x := by
  by_contra hn
  obtain ⟨i,hi,hp⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push Not at hp
  choose l x hx ha hd hh using hp
  let e (n : ℕ) := (B (i n) (l n)).energy (x n)
  have hu (n : ℕ) : e n ∈ Icc (-(K * Real.exp (η*R))) (-ε) := by
    have hq := h.energy (i n) (l n) (x n) (hx n) (ha n)
    refine ⟨(abs_le.mp (hq.trans ?_)).1,(hh n).le⟩
    exact mul_le_mul_of_nonneg_left (Real.exp_monotone
      (mul_le_mul_of_nonneg_left (hd n) h.positive.le)) h.cost.le
  obtain ⟨z,hz,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq (x:=e) hu
  have hz' := g (i ∘ φ) (l ∘ φ) (x ∘ φ) (hi.comp hφ)
    (fun n => ⟨hx _,ha _⟩) ⟨R,fun n => hd _⟩ z ht
  exact (neg_lt_zero.mpr he).not_ge (hz'.trans hz.2)

end Deficit
end ChargeLimit.Selection
