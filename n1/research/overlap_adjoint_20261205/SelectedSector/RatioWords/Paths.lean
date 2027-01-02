import ActiveLaw.Actual
import ActualSelectedRatioOccurrence432

/-! The native list expansion preserves every signed ordered word. Square roots are bounded before summing over the full color coordinates. -/
namespace XuGap.RatioWords
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked
open Matrix ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open WindowJets (Bounds Geometry decay)
variable {G I Γ : Type} {A E : Matrix G G ℝ} {d : G → G → ℝ}
  {σ P Q e a t L H K : ℝ}

theorem step (A E : Matrix G G ℝ) (i j x : G) (l : List G) :
    actualRatioChain A (-E) i j (x::l) = E i x * actualRatioChain A (-E) x j l := by
  simp [actualRatioChain]

theorem nonneg (hA : ∀ i j, 0 ≤ A i j) (hE : ∀ i j, 0 ≤ E i j) (i j : G) (l : List G) :
    0 ≤ actualRatioChain A (-E) i j l := by
  induction l generalizing i with
  | nil => exact hA i j
  | cons x l ih => rw [step]; exact mul_nonneg (hE _ _) (ih x)

theorem half {U V : Matrix G G ℝ}
    (hA : ∀ i j, Real.sqrt |A i j| ≤ U i j) (hE : ∀ i j, Real.sqrt |E i j| ≤ V i j)
    (i j : G) (l : List G) :
    Real.sqrt |actualRatioChain A E i j l| ≤ actualRatioChain U (-V) i j l := by
  induction l generalizing i with
  | nil => exact hA i j
  | cons x l ih =>
    rw [actualRatioChain,abs_mul,abs_neg,Real.sqrt_mul (abs_nonneg _),step]
    exact mul_le_mul (hE i x) (ih x) (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans (hE _ _))

variable [Fintype G] [DecidableEq G]

theorem ordered (A E : Matrix G G ℝ) (i j : G) (n : ℕ) :
    ∑ f : Fin n → G, actualRatioChain A E i j (List.ofFn f) = ((-E)^n*A) i j := by
  induction n generalizing i with
  | zero => simp [actualRatioChain]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => G)).sum_comp,
      Fintype.sum_prod_type,pow_succ',Matrix.mul_assoc,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro x _
    rw [Matrix.neg_apply,← ih x,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    simp [Fin.consEquiv,List.ofFn_succ,actualRatioChain]

end
end XuGap.RatioWords
#print axioms XuGap.RatioWords.step
#print axioms XuGap.RatioWords.nonneg
#print axioms XuGap.RatioWords.half
#print axioms XuGap.RatioWords.ordered
