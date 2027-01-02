import RetainedPaths.KeySum

/-! Take the dependent union of all active labels on the chart. A single bound on the finite partial sums over input words suffices. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open GroupedPaths
variable {Ω K Y I : Type} {α s q h χ B R B₀ : ℝ} {n : I → ℕ}
    [Fintype K] [Fintype Y] [LinearOrder Y]
    (A : Paths Ω α K Y) (C : Paths Ω α K K) (key : ∀ i, Fin (n i) ↪ K) (k : ℕ)

abbrev indices (h χ : ℝ) := Σ i, picks A C (key i) k h χ

def item (a : Ω → I → ℂ) (u : indices A C key k h χ) (y : Finset Y) (x : Ω) :=
  a x u.1 * coefficient A C (key u.1) k u.2 y x

def itemWeight (u : indices A C key k h χ) := penalty A C (key u.1) k u.2

theorem indices_countable [Countable I] (ha : 0 ≤ α) (hh : 0 < h) (hc : 0 ≤ χ)
    (hs : 0 ≤ s) (o : A.cap s) (p : C.cap B) (b : squareRows C.price q) :
    Countable (indices A C key k h χ) := by
  letI : ∀ i, Countable (picks A C (key i) k h χ) :=
    fun i => price_countable A C (key i) k ha hh hc hs o p b
  unfold indices
  infer_instance

variable (ha : 0 ≤ α) (hc : 0 ≤ χ) (pr : 0 < R)
    (cap : R^3 ≤ h) (hs : 0 ≤ s) (hb : 0 ≤ B) (cut : R^2 * Real.exp (-((k+1:ℕ):ℝ)/2) ≤ 1)
    (o : A.cap (s/R^3)) (p : C.cap (B*R^2)) (b : squareRows C.price q)

include ha hc pr cap hs hb cut o p b in
theorem index_sum (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (cost : ∀ v : Finset I, ∑ i ∈ v, w i * (widthCost s q χ B / R^3)^(n i) ≤ B₀) :
    let f := fun u : indices A C key k h χ => w u.1 * paidCost A C (key u.1) k u.2
    Summable f ∧ (∑' u, f u) ≤ B₀ := by
  intro f
  have t (i : I) := key_sum A C (key i) k ha hc pr cap hs hb cut o p b
  have hf (u) : 0 ≤ f u := mul_nonneg (hw _) (paidCost_nonneg _ _ _ _ ha hc _)
  have fin (v : Finset I) : ∑ i ∈ v, ∑' τ, f ⟨i,τ⟩ ≤ B₀ := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans (cost v)
    simp only [f,tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (t i).2 (hw i)
  have hn : 0 ≤ (fun i => ∑' τ, f ⟨i,τ⟩) := fun i => tsum_nonneg (fun τ => hf _)
  have sm : Summable f := (summable_sigma_of_nonneg hf).mpr
    ⟨fun i => (t i).1.mul_left (w i), summable_of_sum_le hn fin⟩
  exact ⟨sm,sm.tsum_sigma.trans_le (Real.tsum_le_of_sum_le hn fin)⟩

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.indices
#print axioms XuGap.RetainedPaths.item
#print axioms XuGap.RetainedPaths.itemWeight
#print axioms XuGap.RetainedPaths.indices_countable
#print axioms XuGap.RetainedPaths.index_sum
