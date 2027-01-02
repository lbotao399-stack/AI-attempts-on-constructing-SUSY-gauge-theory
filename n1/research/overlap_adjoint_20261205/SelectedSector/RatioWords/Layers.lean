import RatioWords.Selection

/-! Word sums from either endpoint. Restrict only the two endpoints, keeping the entire intervening matrix product on the original space. -/
namespace XuGap.RatioWords
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked
open Matrix ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open WindowJets (Bounds Geometry decay)
variable {G I Γ : Type} {A E : Matrix G G ℝ} {d : G → G → ℝ}
  {σ P Q e a t L H K : ℝ}
variable [Fintype G] [DecidableEq G]
variable (g : Geometry d) (hs : 0 ≤ σ) (b : Bounds d σ A a) (c : Bounds d σ E e)

include g hs b c in
theorem powers (n : ℕ) : Bounds d σ (E^n*A) (e^n*a) := by
  induction n with
  | zero => simpa using b
  | succ n ih =>
    rw [pow_succ',pow_succ',Matrix.mul_assoc,mul_assoc]
    exact c.mul ih g hs

theorem layer (A E : Matrix G G ℝ) (i j : G) (n : ℕ) :
    (∑ x : G, ∑ f : Fin n → G, actualRatioChain A (-E) i j (x::List.ofFn f)) =
      (E^(n+1)*A) i j := by
  rw [pow_succ',Matrix.mul_assoc,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro x _
  simp only [step,← Finset.mul_sum,ordered,neg_neg]

variable [Fintype I] (loc : I ↪ G)

include g hs b c in
theorem both (i : I) (n : ℕ) :
    (∑ j, (E^n*A) (loc i) (loc j)) ≤ e^n*a ∧
    (∑ j, (E^n*A) (loc j) (loc i)) ≤ e^n*a := by
  have u := powers g hs b c n
  exact ⟨(WindowJets.restrict_sum loc (fun x => (E^n*A) (loc i) x) (u.nn (loc i))).trans
      (u.rows g hs _),
    (WindowJets.restrict_sum loc (fun x => (E^n*A) x (loc i)) (fun x => u.nn x _)).trans
      (u.cols g hs _)⟩

end
end XuGap.RatioWords
#print axioms XuGap.RatioWords.powers
#print axioms XuGap.RatioWords.layer
#print axioms XuGap.RatioWords.both
