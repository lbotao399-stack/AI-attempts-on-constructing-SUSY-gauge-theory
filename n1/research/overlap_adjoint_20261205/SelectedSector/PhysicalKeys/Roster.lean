import PhysicalKeys.Paid
import OccupiedCover.OneAnchor

/-! Nonnegative disintegration over the original numbered input coefficients followed by independent physical choices at each occurrence. -/
namespace XuGap.PhysicalKeys
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths OccupiedCover
variable {Ω Y I : Type} {N : ℕ} {α s q B R h η : ℝ} {d : I → ℕ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : ∀ i, Fin (d i) ↪ Fin N)

abbrev roster (s q h : ℝ) := Σ i, localChoices A C k (key i) s q h 1

def amount (t : roster A C k key s q h) := ticket A C k (key t.1) t.2

def selection (t : roster A C k key s q h) := forget A C k (key t.1) t.2

variable [Fintype Y]
variable (ha : 0 ≤ α) (pr : 0 < R) (cap : R^3 ≤ h) (hs : 0 ≤ s) (hb : 0 ≤ B)
    (cut : R^2 * Real.exp (-((k+1:ℕ):ℝ)/2) ≤ 1)
    (op : A.cap (s/R^3)) (p : C.cap (B*R^2))

include ha pr cap hs op p in
theorem roster_countable [Countable I] (q : ℝ) :
    Countable (roster A C k key (s/R^3) q h) := by
  letI : ∀ i, Countable (localChoices A C k (key i) (s/R^3) q h 1) :=
    fun i => local_countable A C k (key i) ha ((pow_pos pr 3).trans_le cap)
      (div_nonneg hs (pow_nonneg pr.le 3)) op p q 1
  unfold roster
  infer_instance

include ha pr cap hs hb cut op p in
theorem aggregate (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (top : ∀ l : Finset I, ∑ i ∈ l, w i * (widthCost s q 1 B / R^3)^(d i) ≤ η) :
    let f := fun t : roster A C k key (s/R^3) q h => w t.1 * amount A C k key t
    Summable f ∧ (∑' t, f t) ≤ η := by
  intro f
  have t (i : I) := ticket_width A C k (key i) ha pr cap hs hb cut op p q 1
  have hf (v) : 0 ≤ f v := mul_nonneg (hw _) (ticket_nonneg _ _ _ _
    (div_nonneg hs (pow_nonneg pr.le 3)) ((pow_pos pr 3).trans_le cap).le v.2)
  have fin (l : Finset I) : ∑ i ∈ l, ∑' τ, f ⟨i,τ⟩ ≤ η := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans (top l)
    simp only [f,amount,tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (t i).2 (hw i)
  have nn : 0 ≤ (fun i => ∑' τ, f ⟨i,τ⟩) := fun i => tsum_nonneg fun _ => hf _
  have sm := (summable_sigma_of_nonneg hf).mpr
    ⟨fun i => (t i).1.mul_left (w i),summable_of_sum_le nn fin⟩
  exact ⟨sm,sm.tsum_sigma.trans_le (Real.tsum_le_of_sum_le nn fin)⟩

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.roster
#print axioms XuGap.PhysicalKeys.amount
#print axioms XuGap.PhysicalKeys.selection
#print axioms XuGap.PhysicalKeys.roster_countable
#print axioms XuGap.PhysicalKeys.aggregate
