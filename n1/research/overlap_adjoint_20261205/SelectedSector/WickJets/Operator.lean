import WickJets.Embed

/-! Charge the full family of signed row operators by the original assignment price divided by its positive path fee. Different output coordinates may use different maximizing rows. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths GroupedPaths
variable {Ω X I Y : Type} {N n k : ℕ} {α s q h : ℝ}
variable [Fintype Y] [LinearOrder Y]
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : Fin n ↪ Fin N) (τ : PhysicalKeys.assignment A C k key)

variable (ha : 0 ≤ α) (hh : 0 < h) (hs : 0 ≤ s) (op : A.cap s) (sq : squareRows C.price q)

include ha hh hs op sq in
theorem norm_budget :
    ∃ L : Finset Y → row Y (Fin N) [×n]→L[ℝ] ℂ,
      (∀ y m, L y m = tested A C k key τ h y m) ∧
      ∑ y, ‖L y‖ ≤ PhysicalKeys.payment A C k key s q h 1 τ / PhysicalKeys.fees A C k key 1 τ := by
  have pos := zero_lt_one.trans_le (PhysicalKeys.fees_ge A C k key ha zero_le_one τ)
  refine operator_price _ (div_nonneg
    (PhysicalKeys.payment_nonneg _ _ _ _ hs hh.le q 1 τ) pos.le) ?_
  intro x
  rw [le_div_iff₀ pos,mul_comm,Finset.mul_sum]
  simp only [test_eq]
  exact PhysicalKeys.output_bound (testPaths A _ (vOpen_le key))
    (testPaths C _ (vPair_le (Y := Y) key)) k key ha hh zero_le_one hs op sq τ x

end
end XuGap.WickJets
#print axioms XuGap.WickJets.norm_budget
