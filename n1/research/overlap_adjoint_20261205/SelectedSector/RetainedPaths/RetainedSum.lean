import RetainedPaths.ProductPrice

/-! Recover every coefficient of the literal ordered table by an absolutely convergent sum over short classes and individually retained long paths. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open GroupedPaths
variable {Ω Y : Type} {n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin n) Y) (C : Paths Ω α (Fin n) (Fin n)) (k : ℕ)

open ActualWickTablePolynomial851
variable [Fintype Y] [LinearOrder Y] {B s b h χ : ℝ}

theorem retained_exact (ha : 0 ≤ α) (hs : 0 ≤ s) (o : A.cap s) (p : C.cap B)
    (q : ∀ i, ∑ j, C.price i j ^ 2 ≤ b^2) (x : Ω) (y : Finset Y) :
    HasSum (fun τ => retained A C k τ x y)
      (actualTableRead (fun _ => (Finset.univ : Finset Y).toList)
        (A.read x) (C.read x) (List.finRange n) y) := by
  letI : ∀ i, Nonempty (label A C k i) := nonemptyLabel A C k
  refine slot_exact _ _ (open_sum A C k ha x) (pair_sum A C k ha x) y ?_
  have s1 := price_total A C k ha zero_le_one hs o p b 0
  refine Summable.of_norm_bounded s1.1 (fun τ => ?_)
  have u := charged_read A C k τ ha zero_le_one le_rfl o q (fun _ => x)
  simp only [one_pow, one_mul] at u
  refine le_trans ?_ ((le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (weight_ge A C k ha le_rfl τ)).trans u)
  exact Finset.single_le_sum (f := fun z => ‖retained A C k τ x z‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ y)

theorem retained_total (ha : 0 ≤ α) (hh : 0 ≤ h) (hc : 0 ≤ χ)
    (hs : 0 ≤ s) (o : A.cap s) (p : C.cap B)
    (q : ∀ i, ∑ j, C.price i j ^ 2 ≤ b^2)
    (x : (∀ i, label A C k i) → Finset Y → Ω) :
    let f := fun τ => weight A C k χ τ *
      (∑ y : Finset Y, h^y.card * ‖retained A C k τ (x τ y) y‖)
    Summable f ∧ (∑' τ, f τ) ≤ slotBudget k s b h χ B ^ n := by
  intro f
  have t := price_total A C k ha hh hs o p b χ
  have u (τ) : f τ ≤ price A C k s b h χ τ := charged_read A C k τ ha hh hc o q (x τ)
  have sum : Summable f := Summable.of_nonneg_of_le
    (fun τ => mul_nonneg (zero_le_one.trans (weight_ge A C k ha hc τ))
      (Finset.sum_nonneg (fun y _ => mul_nonneg (pow_nonneg hh _) (norm_nonneg _)))) u t.1
  exact ⟨sum,(sum.tsum_le_tsum u t.1).trans t.2⟩

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.retained_exact
#print axioms XuGap.RetainedPaths.retained_total
