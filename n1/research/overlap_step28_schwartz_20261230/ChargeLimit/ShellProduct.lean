import ChargeLimit.ShellGrowth

/-! The same growth test is closed under arbitrary finite sums
and products. In particular it includes every polynomial bound. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Separated
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}

variable {P : Regulators} {f g : ℕ → ℝ}

namespace Slow

lemma finite_sum {ι : Type} (h : P.Scaling) (s : Finset ι)
    {F : ι → ℕ → ℝ} (he : ∀ i ∈ s, Slow P (F i)) :
    Slow P (fun n => ∑ i ∈ s, F i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using constant h 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (he _ (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => he j (Finset.mem_insert_of_mem hj)))

lemma finite_prod {ι : Type} (h : P.Scaling) (s : Finset ι)
    {F : ι → ℕ → ℝ} (he : ∀ i ∈ s, Slow P (F i)) :
    Slow P (fun n => ∏ i ∈ s, F i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using constant h 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (he _ (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => he j (Finset.mem_insert_of_mem hj)))

theorem polynomial (h : P.Scaling) (d : ℕ) (C : ℝ)
    (hf : ∀ᶠ n in atTop, 0 ≤ f n) (he : ∀ᶠ n in atTop, f n ≤ C * (P.a n)⁻¹ ^ d) :
    Slow P f := ((constant h C).mul (powers h d)).mono hf he

end Slow

end ChargeLimit.Separated
