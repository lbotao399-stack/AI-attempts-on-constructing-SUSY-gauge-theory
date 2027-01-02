import GroupedPaths.LengthTail

/-! The same complete path sum pays every fixed polynomial length moment at any smaller rate. No derivative estimate for the actual path amplitudes is inferred. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators

theorem length_moment {α β x : ℝ} (lt : β < α) (hx : 0 ≤ x) (j : ℕ) :
    x^j * Real.exp (β*x) ≤ (j.factorial : ℝ)/(α-β)^j * Real.exp (α*x) := by
  have pos := sub_pos.mpr lt
  have fact : 0 < (j.factorial : ℝ) := by positivity
  have h := Real.pow_div_factorial_le_exp ((α-β)*x) (mul_nonneg pos.le hx) j
  rw [mul_pow, div_le_iff₀ fact] at h
  rw [show α*x = (α-β)*x + β*x by ring, Real.exp_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < (α-β)^j), mul_comm, mul_comm _ (Real.exp _)]
  exact h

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
theorem polynomial_mass {β : ℝ} (lt : β < α) (j : ℕ)
    (hlo : ∀ i p, 0 ≤ lo i p) (hlp : ∀ i j p, 0 ≤ lp i j p) :
    let f := fun d => (lengthRead lo lp d)^j * Real.exp (β * lengthRead lo lp d) *
      ∑ out : Finset Out, ‖generatedActualPayload a c target h out d‖
    Summable f ∧ (∑' d, f d) ≤ (j.factorial : ℝ)/(α-β)^j * r^n := by
  intro f
  have pos := sub_pos.mpr lt
  have nn : 0 ≤ f := by
    intro d
    have hx := length_nonneg lo lp hlo hlp d
    change 0 ≤ f d
    unfold f
    positivity
  have bound (u : Finset (∀ i, SlotChoice (O := O) (P := P) i)) :
      ∑ d ∈ u, f d ≤ (j.factorial : ℝ)/(α-β)^j * r^n := by
    have h := partial_rate lo lp a c target h ho hp rows hr budget u
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h
      (by positivity : 0 ≤ (j.factorial : ℝ)/(α-β)^j))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (length_moment lt (length_nonneg lo lp hlo hlp d) j)
      (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  exact ⟨summable_of_sum_le nn bound, Real.tsum_le_of_sum_le nn bound⟩

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.length_moment
#print axioms XuGap.GroupedPaths.polynomial_mass
