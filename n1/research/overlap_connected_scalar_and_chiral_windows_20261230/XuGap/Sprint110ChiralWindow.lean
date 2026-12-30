import XuGap.Sprint110Exchange
import XuGap.Sprint110ScalarShell
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Bridge from the separated chiral sector square to a same-sequence
lower bound. The sector measure may have arbitrary multiplicity at a sign. -/
noncomputable section
open Finset Filter Topology MeasureTheory

namespace XuGap.Sprint110
variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} [IsProbabilityMeasure μ]

theorem sector_moment (v : Λ → ℂ) {c : ℂ} (hc : c ≠ 0)
    (hsq : ∀ᵐ l ∂μ, v l ^ 2 = c ^ 2) (hz : ∫ l, v l ∂μ = 0) (n : ℕ) :
    (∫ l, (v l / c) ^ n ∂μ) = evenM n := by
  have he : ∀ᵐ l ∂μ, (v l / c) ^ n = (v l / c) ^ (n % 2) := by
    filter_upwards [hsq] with l h
    have h1 : (v l / c) ^ 2 = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ hc)]
    calc
      _ = (v l / c) ^ (n % 2 + 2 * (n / 2)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, h1, one_pow, mul_one]
  rw [integral_congr_ae he]
  unfold evenM
  by_cases hn : n % 2 = 0
  · rw [if_pos hn, hn]
    exact integral_eq_const (Eventually.of_forall fun _ => pow_zero _)
  · rw [if_neg hn, show n % 2 = 1 by omega]
    simp only [pow_one, integral_div, hz, zero_div]

/-- X is fixed *before* either limit. A uniform bound would have to work
for every such window, hence already fails on the separated subfamily.
No hypothesis of convergence for the extracted scalar is used. -/
theorem chiral_obstruction {α ι : Type*} [Infinite α] [DecidableEq ι]
    (v : Λ → ℂ) {c : ℂ} (hc : c ≠ 0) (hsq : ∀ᵐ l ∂μ, v l ^ 2 = c ^ 2)
    (hz : ∫ l, v l ∂μ = 0)
    (f g : α → ℕ × ℕ → Finset ι → ℂ) (S : Finset ι) (hS : S.card = 3 ∨ S.card = 5)
    (hf : ∀ x, ∀ T ⊆ S, Tendsto (fun l => f x l T) ordered
      (𝓝 (∫ l, (v l / c) ^ T.card ∂μ)))
    (hg : ∀ x, ∀ T ⊆ S, Tendsto (fun l => g x l T) ordered
      (𝓝 (∫ l, (v l / c) ^ (T.card+1) ∂μ)))
    (scalar : ℕ × ℕ → α → ℂ) (C : ℝ)
    (hscalar : ∀ X : Finset α, ∀ᶠ l in ordered, ∑ x ∈ X, ‖scalar l x‖ ≤ C)
    (B : ℝ) :
    ∃ X : Finset α, ∀ᶠ i in atTop, ∀ᶠ j in atTop,
      B < ‖∑ x ∈ X, (jet (f x (i,j)) (g x (i,j)) S - scalar (i,j) x)‖ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (B+C))
  obtain ⟨X,hX⟩ := Finset.exists_card_eq (α := α) n
  rw [← hX] at hn
  have hp := lt_of_le_of_lt (le_max_left _ _) hn
  have hb := lt_of_le_of_lt (le_max_right _ _) hn
  have hx : X.Nonempty := card_pos.mp (by exact_mod_cast hp)
  simp only [sector_moment v hc hsq hz] at hf hg
  have h := terminal_window X hx f g S hS (fun x _ => hf x) (fun x _ => hg x)
    scalar C (hscalar X)
  refine ⟨X, h.mono (fun i hi => hi.mono (fun j hj => ?_))⟩
  exact lt_trans (by linarith : B < (X.card : ℝ) - C) hj

/-- In any commutative coefficient algebra, inserting the spectator in
exp(W) R brings the mixed scalar derivative dW into the terminal factor.
Here E = exp(W), and dR is the coefficient of the spectator in R. -/
theorem pin_extracted {A : Type*} [CommRing A] (E R dW dR : A) :
    E * R + (E * dW * R + E * dR) = E * (R + dR + dW * R) := by ring

end XuGap.Sprint110

#print axioms XuGap.Sprint110.sector_moment
#print axioms XuGap.Sprint110.chiral_obstruction
#print axioms XuGap.Sprint110.pin_extracted
