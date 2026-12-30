import XuGap.WardDeflatedCumulative

/-!
# Every spectral coefficient under a projected physical column
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

variable [Nonempty I]

theorem weighted_columns (f : ℕ → ℝ) :
    ∑ i, energy (column A i) *
      (∑ u : Finset I, item (levels (remove A (column A i))) u * f u.card) =
    ∑ u : Finset I, item (levels A) u * (u.card:ℝ) * f (u.card-1) := by
  let d (v : I × Finset I) := v.2.card
  let x (v : I × Finset I) :=
    energy (column A v.1) * item (levels (remove A (column A v.1))) v.2
  let e (u : Finset I) := u.card-1
  let y (u : Finset I) := item (levels A) u * (u.card:ℝ)
  have h (q : ℕ) : cutSum d x q = cutSum e y q := by
    simp only [cutSum,Fintype.sum_prod_type,d,x,e,y,Nat.sub_le_iff_le_add]
    rw [← show (∑ i, energy (column A i) *
        totalThrough (levels (remove A (column A i))) q) =
        ∑ i, ∑ u : Finset I, if u.card ≤ q then energy (column A i) *
            item (levels (remove A (column A i))) u else 0 from by
          simp only [totalThrough, Finset.mul_sum,mul_ite,mul_zero]]
    exact counted_total A q
  simpa only [Fintype.sum_prod_type,d,e,x,y,Finset.mul_sum,← mul_assoc] using
    distribution d e x y h f (n := Fintype.card I)
      (fun _ => Finset.card_le_univ _) (fun u => (Nat.sub_le u.card 1).trans
        (Finset.card_le_univ _))

#print axioms XuGap.WardDeflated.weighted_columns

end XuGap.WardDeflated
