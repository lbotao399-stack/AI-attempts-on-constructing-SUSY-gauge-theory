import GroupedPaths.LengthRate

/-! Absolute convergence at the supplied connected length rate for the complete signed payload. No volume or number of output slots occurs in the bound. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualGeneratedPathRow851 ActualRecordPathAssignments851 ActualWickGeneratedBase851
open ActualSignedWickAssignmentRead851 ActualExteriorCoefficientRead851 ActualCanonicalOpenWord851
open ActualWickOrderedRecords851 ActualOrderedPathProduct851 MagneticGrid
variable {n : ℕ} {O : Fin n → Type} {P : (i : Fin n) → Fin n → Type}
    {Out : Type} [LinearOrder Out]
variable (lo : ∀ i, O i → ℝ) (lp : ∀ i j, P i j → ℝ)
variable (a : ∀ i, O i → ℂ) (c : ∀ i j, P i j → ℂ) (target : ∀ i, O i → Out)
    (h : ℝ)
variable [Fintype Out]
variable {wo : ∀ i, O i → ℝ} {wp : ∀ i j, P i j → ℝ} {s b r α : ℝ}
    (ho : ∀ i p, ‖a i p‖ ≤ wo i p) (hp : ∀ i j p, ‖c i j p‖ ≤ wp i j p)
    (rows : Rows (openWeight lo wo α) (pairWeight lp wp α) s b)
    (hr : 0 < r) (budget : s + b / (r*h^2) ≤ r)

include ho hp rows hr budget in
theorem partial_rate (u : Finset (∀ i, SlotChoice (O := O) (P := P) i)) :
    (∑ d ∈ u, Real.exp (α * lengthRead lo lp d) *
      ∑ out : Finset Out, ‖generatedActualPayload a c target h out d‖) ≤ r^n := by
  have o (i : Fin n) (x : O i) : 0 ≤ openWeight lo wo α i x :=
    mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans (ho i x))
  have p (i j : Fin n) (x : P i j) : 0 ≤ pairWeight lp wp α i j x :=
    mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans (hp i j x))
  refine free_accept_total accept partner u
    (price (openWeight lo wo α) (pairWeight lp wp α) h r) r
    (price_nonneg _ _ hr o p) (price_accept _ _ h r) (price_row _ _ hr budget rows.opn rows.pair) _ ?_
  intro d
  rcases assigned_bound a c target h wo wp ho hp hr d with z | ⟨hd, good⟩
  · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le z)
  · refine Or.inr ⟨hd, ?_⟩
    rw [product_length]
    exact mul_le_mul_of_nonneg_left good (Real.exp_pos _).le

include ho hp rows hr budget in
theorem complete_rate :
    Summable (fun d => Real.exp (α * lengthRead lo lp d) *
      ∑ out : Finset Out, ‖generatedActualPayload a c target h out d‖) ∧
    (∑' d, Real.exp (α * lengthRead lo lp d) *
      ∑ out : Finset Out, ‖generatedActualPayload a c target h out d‖) ≤ r^n := by
  have nonneg : 0 ≤ (fun d => Real.exp (α * lengthRead lo lp d) *
      ∑ out : Finset Out, ‖generatedActualPayload a c target h out d‖) :=
    fun _ => mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have bound := partial_rate lo lp a c target h ho hp rows hr budget
  exact ⟨summable_of_sum_le nonneg bound, Real.tsum_le_of_sum_le nonneg bound⟩

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.partial_rate
#print axioms XuGap.GroupedPaths.complete_rate
