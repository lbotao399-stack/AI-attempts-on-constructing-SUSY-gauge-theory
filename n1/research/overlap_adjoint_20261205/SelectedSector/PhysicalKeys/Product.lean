import PhysicalKeys.AllChoices

/-! The positive charge uses the entire physical row before any set of words is chosen. It factors over the occurrences. -/
namespace XuGap.PhysicalKeys
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths
variable {Ω Y : Type} {N n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : Fin n ↪ Fin N)

variable {s q h χ B : ℝ}

def payment (s q h χ : ℝ) (τ : assignment A C k key) :=
  (∏ i, charge A C k s q h χ (τ i)) / h^n

def fees (χ : ℝ) (τ : assignment A C k key) := ∏ i, fee A C k χ (τ i)

theorem payment_nonneg (hs : 0 ≤ s) (hh : 0 ≤ h) (q χ : ℝ) (τ : assignment A C k key) :
    0 ≤ payment A C k key s q h χ τ :=
  div_nonneg (Finset.prod_nonneg fun _ _ => charge_nn A C k hs hh q χ _) (pow_nonneg hh n)

theorem fees_ge (ha : 0 ≤ α) (hc : 0 ≤ χ) (τ : assignment A C k key) :
    1 ≤ fees A C k key χ τ :=
  Finset.one_le_prod fun _ _ => fee_ge A C k ha hc _

theorem payment_bound [Fintype Y] (ha : 0 ≤ α) (hh : 0 < h) (hs : 0 ≤ s)
    (o : A.cap s) (p : C.cap B) (q χ : ℝ) :
    Summable (payment A C k key s q h χ) ∧
    (∑' τ, payment A C k key s q h χ τ) ≤ (slotBudget k s q h χ B / h)^n := by
  have price (v : Finset (assignment A C k key)) :
      ∑ τ ∈ v, payment A C k key s q h χ τ ≤ (slotBudget k s q h χ B / h)^n := by
    rw [div_pow]
    unfold payment
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right
      (product_bound (fun i => charge A C k (i := key i) s q h χ)
        (fun _ => charge_nn A C k hs hh.le q χ)
        (fun i => one_slot A C k ha hh.le hs o p q χ (key i)) v)
      (pow_nonneg hh.le _)
  have z := payment_nonneg A C k key hs hh.le q χ
  exact ⟨summable_of_sum_le z price,Real.tsum_le_of_sum_le z price⟩

variable [Fintype Y] [LinearOrder Y]

theorem output_bound (ha : 0 ≤ α) (hh : 0 < h) (hc : 0 ≤ χ) (hs : 0 ≤ s)
    (o : A.cap s) (b : squareRows C.price q) (τ : assignment A C k key)
    (x : Finset Y → Ω) :
    (∑ y, fees A C k key χ τ * ‖reading A C k key h τ (x y) y‖) ≤
      payment A C k key s q h χ τ := by
  by_cases e : τ ∈ Set.range (expand A C k key)
  · obtain ⟨t,rfl⟩ := e
    simp only [restrict_read]
    have f := scaled_read (restrictOpen A key) (restrictPair C key) k ha hh hc
      (fun i => o (key i)) (restrict_square C key b) t x
    simpa only [fees,payment,expand,fee_lift,charge_lift,weight,RetainedPaths.price] using f
  · simp only [fun y => zero_read A C k key h (x y) y τ e,norm_zero,mul_zero,Finset.sum_const_zero]
    exact payment_nonneg _ _ _ _ hs hh.le q χ τ

theorem output_sup (ha : 0 ≤ α) (hh : 0 < h) (hc : 0 ≤ χ) (hs : 0 ≤ s)
    (o : A.cap s) (b : squareRows C.price q) (τ : assignment A C k key) :
    (∑ y, ⨆ x, fees A C k key χ τ * ‖reading A C k key h τ x y‖) ≤
      payment A C k key s q h χ τ :=
  sum_sup (fun y x => fees A C k key χ τ * ‖reading A C k key h τ x y‖)
    (fun _ _ => mul_nonneg (zero_le_one.trans (fees_ge A C k key ha hc τ)) (norm_nonneg _))
    _ (payment_nonneg A C k key hs hh.le q χ τ) (output_bound A C k key ha hh hc hs o b τ)

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.payment
#print axioms XuGap.PhysicalKeys.fees
#print axioms XuGap.PhysicalKeys.payment_nonneg
#print axioms XuGap.PhysicalKeys.fees_ge
#print axioms XuGap.PhysicalKeys.payment_bound
#print axioms XuGap.PhysicalKeys.output_bound
#print axioms XuGap.PhysicalKeys.output_sup
