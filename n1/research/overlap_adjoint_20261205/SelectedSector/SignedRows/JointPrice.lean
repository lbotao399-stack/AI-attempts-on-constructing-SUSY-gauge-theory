import SignedRows.ClassPrices

/-! Summation over all input words and their dependent class vectors. Each coefficient is charged once. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
variable {Ω K Y : Type} {α s b h : ℝ} {I : Type} {n : I → ℕ} [Fintype K] [Fintype Y] [LinearOrder Y]
  (A : Paths Ω α K Y) (C : Paths Ω α K K) (key : ∀ i, Fin (n i) ↪ K)
  {a : Ω → I → ℂ} {B₀ : ℝ}

omit [Fintype K] in
theorem joint_price (hh : 0 < h) (o : A.cap s)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (cost : ∀ v : Finset I, ∑ i ∈ v, w i *
      ((1-Real.exp (-(1:ℝ)/4))⁻¹ * (Real.sqrt (1+b^2)*(1+h*s)) / h)^(n i) ≤ B₀) :
    Summable (fun u : Σ i, Fin (n i) → ℕ => w u.1 * classPrice A key b h u) ∧
    (∑' u : Σ i, Fin (n i) → ℕ, w u.1 * classPrice A key b h u) ≤ B₀ := by
  let f := fun u : Σ i, Fin (n i) → ℕ => w u.1 * classPrice A key b h u
  have hf (u) : 0 ≤ f u := mul_nonneg (hw _) (classPrice_nn A key hh _)
  have fin (v : Finset I) : ∑ i ∈ v, ∑' τ, f ⟨i,τ⟩ ≤ B₀ := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans (cost v)
    simp only [f,tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (classPrice_total A key hh o i).2 (hw i)
  have hn : 0 ≤ (fun i => ∑' τ, f ⟨i,τ⟩) := fun i => tsum_nonneg (fun τ => hf _)
  have sm : Summable f := (summable_sigma_of_nonneg hf).mpr
    ⟨fun i => (classPrice_total A key (b := b) hh o i).1.mul_left (w i), summable_of_sum_le hn fin⟩
  exact ⟨sm,sm.tsum_sigma.trans_le (Real.tsum_le_of_sum_le hn fin)⟩

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.joint_price
