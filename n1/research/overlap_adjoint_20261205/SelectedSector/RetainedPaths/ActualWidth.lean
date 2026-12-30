import RetainedPaths.UniformWidth
import SignedRows.SquareSums

/-! The cut exists with logarithmic growth. For any admissible cut the complete weighted expansion pays the stated power of the physical width, also for degree zero. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open GroupedPaths
variable {Ω Y : Type} {n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin n) Y) (C : Paths Ω α (Fin n) (Fin n)) (k : ℕ)

variable [Fintype Y] [LinearOrder Y] {R B s b h χ : ℝ}

theorem choose_cut (p : 0 < R) :
    R^2 * Real.exp (-((⌈2*Real.log (R^2)⌉₊ + 1 : ℕ):ℝ)/2) ≤ 1 := by
  rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _),
    ← Real.log_le_iff_le_exp (pow_pos p 2),Nat.cast_add,Nat.cast_one]
  linarith only [Nat.le_ceil (2*Real.log (R^2))]

theorem physical_width (ha : 0 ≤ α) (hc : 0 ≤ χ) (pr : 0 < R)
    (cap : R^3 ≤ h) (hs : 0 ≤ s) (hb : 0 ≤ B) (cut : R^2 * Real.exp (-((k+1:ℕ):ℝ)/2) ≤ 1)
    (o : A.cap (s/R^3)) (p : C.cap (B*R^2)) (q : squareRows C.price b) :
    let f := fun τ => ∑ y, envelope A C k h χ τ y
    Summable f ∧ (∑' τ, f τ) ≤ (widthCost s b χ B / R^3) ^ n := by
  have hh := (pow_pos pr 3).trans_le cap
  have w := complete_cost A C k ha hh hc (div_nonneg hs (pow_nonneg pr.le _)) o p q
  exact ⟨w.1,w.2.trans (pow_le_pow_left₀ (width_nonneg pr hs hb h hh k b χ)
    (width_factor pr cap hs hb cut) n)⟩

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.choose_cut
#print axioms XuGap.RetainedPaths.physical_width
