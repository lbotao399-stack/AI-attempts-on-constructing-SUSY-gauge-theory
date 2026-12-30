import PhysicalKeys.Independent

/-! Summing the independent product on one arbitrary input vertex still gives the physical width gain. No compatible receiver, accepted contraction or other vertex is required for this price. -/
namespace XuGap.PhysicalKeys
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths
variable {Ω Y : Type} {N n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : Fin n ↪ Fin N)

variable {s q B h χ R : ℝ}

def ticket (τ : localChoices A C k key s q h χ) :=
  payment A C k key s q h χ (forget A C k key τ)

theorem ticket_nonneg (hs : 0 ≤ s) (hh : 0 ≤ h) (τ : localChoices A C k key s q h χ) :
    0 ≤ ticket A C k key τ := payment_nonneg A C k key hs hh q χ _

variable [Fintype Y]

theorem ticket_sum (ha : 0 ≤ α) (hh : 0 < h) (hs : 0 ≤ s)
    (o : A.cap s) (p : C.cap B) (q χ : ℝ) :
    let f := fun τ : localChoices A C k key s q h χ => ticket A C k key τ
    Summable f ∧ (∑' τ, f τ) ≤ (slotBudget k s q h χ B/h)^n := by
  intro f
  have ht := payment_bound A C k key ha hh hs o p q χ
  have inj := forget_inj A C k key s q h χ
  have keep : Function.support (payment A C k key s q h χ) ⊆
      Set.range (forget A C k key (s := s) (q := q) (h := h) (χ := χ)) :=
    fun τ hτ => by_contra fun bad => hτ (outside A C k key s q h χ τ bad)
  exact ⟨ht.1.comp_injective inj,(inj.tsum_eq keep).trans_le ht.2⟩

theorem ticket_width (ha : 0 ≤ α) (pr : 0 < R) (cap : R^3 ≤ h) (hs : 0 ≤ s) (hb : 0 ≤ B)
    (cut : R^2 * Real.exp (-((k+1:ℕ):ℝ)/2) ≤ 1)
    (o : A.cap (s/R^3)) (p : C.cap (B*R^2)) (q χ : ℝ) :
    let f := fun τ : localChoices A C k key (s/R^3) q h χ => ticket A C k key τ
    Summable f ∧ (∑' τ, f τ) ≤ (widthCost s q χ B / R^3)^n := by
  have hh := (pow_pos pr 3).trans_le cap
  have e := ticket_sum A C k key ha hh (div_nonneg hs (pow_nonneg pr.le 3)) o p q χ
  exact ⟨e.1,e.2.trans (pow_le_pow_left₀ (width_nonneg pr hs hb h hh k q χ)
    (width_factor pr cap hs hb cut) n)⟩

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.ticket
#print axioms XuGap.PhysicalKeys.ticket_nonneg
#print axioms XuGap.PhysicalKeys.ticket_sum
#print axioms XuGap.PhysicalKeys.ticket_width
