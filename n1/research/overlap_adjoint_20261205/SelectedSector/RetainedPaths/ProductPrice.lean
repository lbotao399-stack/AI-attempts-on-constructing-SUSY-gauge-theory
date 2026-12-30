import RetainedPaths.OneSlot

/-! Upper-bound all label vectors, including those that give zero because long receivers collide. The exact table still enforces disjointness and ordering. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open GroupedPaths
variable {Ω Y : Type} {n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin n) Y) (C : Paths Ω α (Fin n) (Fin n)) (k : ℕ)
variable {i : Fin n} {b s h χ ε : ℝ}

theorem product_bound {K : Fin n → Type} {M : ℝ} (z : ∀ i, K i → ℝ)
    (hp : ∀ i u, 0 ≤ z i u) (ht : ∀ i, Summable (z i) ∧ (∑' u, z i u) ≤ M)
    (v : Finset (∀ i, K i)) :
    (∑ τ ∈ v, ∏ i, z i (τ i)) ≤ M^n := by
  classical
  let w := fun i => v.image (fun τ => τ i)
  have h : v ⊆ Fintype.piFinset w := fun τ hv =>
    Fintype.mem_piFinset.mpr (fun i => Finset.mem_image.mpr ⟨τ,hv,rfl⟩)
  refine (Finset.sum_le_sum_of_subset_of_nonneg h
    (fun _ _ _ => Finset.prod_nonneg (fun _ _ => hp _ _))).trans ?_
  rw [← Finset.prod_univ_sum w z]
  calc
    _ ≤ ∏ _i : Fin n, M := Finset.prod_le_prod
      (fun i _ => Finset.sum_nonneg (fun _ _ => hp _ _))
      (fun i _ => ((ht i).1.sum_le_tsum _ (fun u _ => hp i u)).trans (ht i).2)
    _ = _ := by simp

def weight (χ : ℝ) (τ : ∀ i, label A C k i) := ∏ i, fee A C k χ (τ i)
def price (s b h χ : ℝ) (τ : ∀ i, label A C k i) := ∏ i, charge A C k s b h χ (τ i)

theorem weight_ge (ha : 0 ≤ α) (hc : 0 ≤ χ) (τ : ∀ i, label A C k i) :
    1 ≤ weight A C k χ τ := Finset.one_le_prod (fun _ _ => fee_ge A C k ha hc _)

theorem price_nn (hs : 0 ≤ s) (hh : 0 ≤ h) (b χ : ℝ) (τ : ∀ i, label A C k i) :
    0 ≤ price A C k s b h χ τ := Finset.prod_nonneg (fun _ _ => charge_nn A C k hs hh b χ _)

theorem price_total [Fintype Y] {B : ℝ} (ha : 0 ≤ α) (hh : 0 ≤ h) (hs : 0 ≤ s)
    (o : A.cap s) (p : C.cap B) (b χ : ℝ) :
    Summable (price A C k s b h χ) ∧
    (∑' τ, price A C k s b h χ τ) ≤ slotBudget k s b h χ B ^ n := by
  have f := product_bound (fun i => charge A C k (i := i) s b h χ)
    (fun _ => charge_nn A C k hs hh b χ) (one_slot A C k ha hh hs o p b χ)
  have z := price_nn A C k hs hh b χ
  exact ⟨summable_of_sum_le z f,Real.tsum_le_of_sum_le z f⟩

theorem charged_read [Fintype Y] [LinearOrder Y] (τ : ∀ i, label A C k i)
    (ha : 0 ≤ α) (hh : 0 ≤ h) (hc : 0 ≤ χ) (o : A.cap s)
    (q : ∀ i, ∑ j, C.price i j ^ 2 ≤ b^2) (x : Finset Y → Ω) :
    weight A C k χ τ * (∑ y : Finset Y, h^y.card * ‖retained A C k τ (x y) y‖) ≤
      price A C k s b h χ τ := by
  unfold price charge
  rw [Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (fixed_read A C k τ ha hh o q x)
    (zero_le_one.trans (weight_ge A C k ha hc τ))

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.product_bound
#print axioms XuGap.RetainedPaths.weight
#print axioms XuGap.RetainedPaths.price
#print axioms XuGap.RetainedPaths.weight_ge
#print axioms XuGap.RetainedPaths.price_nn
#print axioms XuGap.RetainedPaths.price_total
#print axioms XuGap.RetainedPaths.charged_read
