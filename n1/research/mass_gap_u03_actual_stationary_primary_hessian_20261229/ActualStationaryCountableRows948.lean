import XuGap.ActualNativeStationaryRows

/-! Exact countable closure of the original one/two-curvature row
receiver. No finite truncation is substituted for the actual sum. -/
noncomputable section
namespace XuGap.ActualStationaryCountableRows948
open scoped BigOperators Matrix
open XuGap.ActualNativeStationaryRows XuGap.ActualMagneticGraphBound
variable {I Λ : Type*} [Fintype I]

def weightedCoeff (a : ℝ) (t : RowTerm) : ℝ := ‖t.coef‖ * Real.exp (a*t.radius)

def countableRows (t : I → I → Λ → RowTerm) : Matrix I I ℂ :=
  fun i j => ∑' l, (t i j l).val

theorem term_summable (t : Λ → RowTerm) (ε B a : ℝ) (n : ℕ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hB : 1 ≤ B) (ha : 0 ≤ a)
    (hf : ∀ l, ‖(t l).first‖ ≤ if (t l).winding then B else ε)
    (hs : ∀ l z, (t l).second = some z → ‖z‖ ≤ if (t l).winding then B else ε)
    (hw : ∀ l, (t l).winding = true → n ≤ (t l).radius)
    (h : Summable (fun l => weightedCoeff a (t l))) :
    Summable (fun l => ‖(t l).val‖) := by
  apply Summable.of_nonneg_of_le (fun l => norm_nonneg _) _ (h.mul_right (ε+B^2*Real.exp (-a*n)))
  intro l
  exact term_weighted _ ε B a n hε hε1 hB ha (hf l) (hs l) (hw l)

theorem countable_entry (t : Λ → RowTerm) (ε B a : ℝ) (n : ℕ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hB : 1 ≤ B) (ha : 0 ≤ a)
    (hf : ∀ l, ‖(t l).first‖ ≤ if (t l).winding then B else ε)
    (hs : ∀ l z, (t l).second = some z → ‖z‖ ≤ if (t l).winding then B else ε)
    (hw : ∀ l, (t l).winding = true → n ≤ (t l).radius)
    (h : Summable (fun l => weightedCoeff a (t l))) :
    ‖∑' l, (t l).val‖ ≤ (∑' l, weightedCoeff a (t l))*(ε+B^2*Real.exp (-a*n)) := by
  have hs' := term_summable t ε B a n hε hε1 hB ha hf hs hw h
  calc
    _ ≤ ∑' l, ‖(t l).val‖ := norm_tsum_le_tsum_norm hs'
    _ ≤ ∑' l, weightedCoeff a (t l)*(ε+B^2*Real.exp (-a*n)) :=
      hs'.tsum_le_tsum (fun l => term_weighted _ ε B a n hε hε1 hB ha (hf l) (hs l) (hw l))
        (h.mul_right _)
    _ = _ := tsum_mul_right

theorem countable_row (w : I → I → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (t : I → I → Λ → RowTerm) (ε B a A : ℝ) (n : ℕ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hB : 1 ≤ B) (ha : 0 ≤ a)
    (hf : ∀ i j l, ‖(t i j l).first‖ ≤ if (t i j l).winding then B else ε)
    (hs : ∀ i j l z, (t i j l).second = some z → ‖z‖ ≤ if (t i j l).winding then B else ε)
    (hwind : ∀ i j l, (t i j l).winding = true → n ≤ (t i j l).radius)
    (hS : ∀ i j, Summable (fun l => weightedCoeff a (t i j l)))
    (hA : ∀ i, ∑ j, w i j * ∑' l, weightedCoeff a (t i j l) ≤ A) :
    rowBound w (countableRows t) (A*(ε+B^2*Real.exp (-a*n))) := by
  intro i
  let D := ε+B^2*Real.exp (-a*n)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  calc
    _ ≤ ∑ j, w i j * ((∑' l, weightedCoeff a (t i j l))*D) :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
        (countable_entry (t i j) ε B a n hε hε1 hB ha (hf i j) (hs i j) (hwind i j) (hS i j)) (hw i j))
    _ = (∑ j, w i j * ∑' l, weightedCoeff a (t i j l))*D := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hA i) hD

theorem countable_col (w : I → I → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (t : I → I → Λ → RowTerm) (ε B a A : ℝ) (n : ℕ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hB : 1 ≤ B) (ha : 0 ≤ a)
    (hf : ∀ i j l, ‖(t i j l).first‖ ≤ if (t i j l).winding then B else ε)
    (hs : ∀ i j l z, (t i j l).second = some z → ‖z‖ ≤ if (t i j l).winding then B else ε)
    (hwind : ∀ i j l, (t i j l).winding = true → n ≤ (t i j l).radius)
    (hS : ∀ i j, Summable (fun l => weightedCoeff a (t i j l)))
    (hA : ∀ j, ∑ i, w i j * ∑' l, weightedCoeff a (t i j l) ≤ A) :
    colBound w (countableRows t) (A*(ε+B^2*Real.exp (-a*n))) := by
  intro j
  exact countable_row (fun i j => w j i) (fun i j => hw j i) (fun i j => t j i)
    ε B a A n hε hε1 hB ha (fun i j => hf j i) (fun i j => hs j i)
    (fun i j => hwind j i) (fun i j => hS j i) hA j

end XuGap.ActualStationaryCountableRows948
end

#print axioms XuGap.ActualStationaryCountableRows948.term_summable
#print axioms XuGap.ActualStationaryCountableRows948.countable_entry
#print axioms XuGap.ActualStationaryCountableRows948.countable_row
#print axioms XuGap.ActualStationaryCountableRows948.countable_col
