import SignedRows.KeyLayers

/-! The positive price at a fixed support class pays all exterior outputs simultaneously. It is independent of the field. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
variable {Ω K Y : Type} {α s b h : ℝ} {I : Type} {n : I → ℕ} [Fintype K] [Fintype Y] [LinearOrder Y]
  (A : Paths Ω α K Y) (C : Paths Ω α K K) (key : ∀ i, Fin (n i) ↪ K)
  {a : Ω → I → ℂ} {B₀ : ℝ}

def classPrice (b h : ℝ) (u : Σ i, Fin (n i) → ℕ) :=
  ∑ y : Finset Y, wordPrice A (key u.1) u.2 b h y

omit [Fintype K] in
theorem classPrice_nn (hh : 0 < h) (u : Σ i, Fin (n i) → ℕ) :
    0 ≤ classPrice A key b h u :=
  Finset.sum_nonneg fun y _ => layerPrice_nn _ _ hh y

omit [Fintype K] in
theorem classPrice_total (hh : 0 < h) (o : A.cap s) (i : I) :
    Summable (fun τ => classPrice A key b h ⟨i,τ⟩) ∧
    (∑' τ, classPrice A key b h ⟨i,τ⟩) ≤
      ((1-Real.exp (-(1:ℝ)/4))⁻¹ * (Real.sqrt (1+b^2)*(1+h*s)) / h)^(n i) := by
  obtain ⟨summ,cost⟩ := word_total A (key i) (b := b) hh o
  rw [summ.tsum_prod] at cost
  have h0 : 0 ≤ fun u : (Fin (n i) → ℕ) × Finset Y => wordPrice A (key i) u.1 b h u.2 :=
    fun u => layerPrice_nn _ _ hh _
  have sm := ((summable_prod_of_nonneg h0).mp summ).2
  simpa only [tsum_fintype,classPrice] using And.intro sm cost

theorem classPrice_bound (ha : 0 ≤ α) (c : squareRows C.price b) (hh : 0 < h)
    (u : Σ i, Fin (n i) → ℕ) (field : Finset Y → Ω) :
    (∑ y, reserve u.2 * ‖wordLayer A C (key u.1) (field y) u.2 h y‖) ≤
      classPrice A key b h u :=
  Finset.sum_le_sum fun y _ => word_charge _ _ _ (field y) ha c hh _ y

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.classPrice
#print axioms XuGap.SignedRows.classPrice_nn
#print axioms XuGap.SignedRows.classPrice_total
#print axioms XuGap.SignedRows.classPrice_bound
