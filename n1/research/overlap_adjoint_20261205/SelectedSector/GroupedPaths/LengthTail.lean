import GroupedPaths.LengthMass

/-! Discard any set of full assignments all of whose total lengths exceed the threshold. The omitted absolute mass controls the sum of coefficient errors over the whole output basis. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators

theorem discard_bound {D Y : Type} [Fintype Y] (F : Y → D → ℂ) (L : D → ℝ)
    (S : Set D) {α R B : ℝ} (ha : 0 ≤ α) (hS : ∀ d ∉ S, R ≤ L d)
    (sm : ∀ y, Summable (F y))
    (sw : Summable (fun d => Real.exp (α * L d) * ∑ y, ‖F y d‖))
    (cost : (∑' d, Real.exp (α * L d) * ∑ y, ‖F y d‖) ≤ B) :
    (∑ y, ‖(∑' d, F y d) - ∑' d, S.indicator (F y) d‖) ≤ Real.exp (-(α*R)) * B := by
  classical
  let e := fun y d => F y d - S.indicator (F y) d
  have se (y : Y) : Summable (fun d => ‖e y d‖) :=
    ((sm y).sub ((sm y).indicator S)).norm
  have point (d : D) : (∑ y, ‖e y d‖) ≤
      Real.exp (-(α*R)) * (Real.exp (α * L d) * ∑ y, ‖F y d‖) := by
    by_cases hd : d ∈ S
    · simp only [e, Set.indicator_of_mem hd, sub_self, norm_zero, Finset.sum_const_zero]
      positivity
    · simp only [e, Set.indicator_of_notMem hd, sub_zero]
      rw [← mul_assoc, ← Real.exp_add]
      refine le_mul_of_one_le_left (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) ?_
      exact Real.one_le_exp_iff.mpr (by linarith only [mul_le_mul_of_nonneg_left (hS d hd) ha])
  calc
    _ ≤ ∑ y, ∑' d, ‖e y d‖ := by
      apply Finset.sum_le_sum
      intro y _
      rw [← (sm y).tsum_sub ((sm y).indicator S)]
      exact norm_tsum_le_tsum_norm (se y)
    _ = ∑' d, ∑ y, ‖e y d‖ := (Summable.tsum_finsetSum (f := fun y d => ‖e y d‖)
      (fun y _ => se y)).symm
    _ ≤ ∑' d, Real.exp (-(α*R)) * (Real.exp (α * L d) * ∑ y, ‖F y d‖) :=
      Summable.tsum_le_tsum point (summable_sum (fun y _ => se y)) (sw.mul_left _)
    _ ≤ _ := by
      rw [sw.tsum_mul_left]
      exact mul_le_mul_of_nonneg_left cost (Real.exp_pos _).le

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
theorem path_tail (S : Set (∀ i, SlotChoice (O := O) (P := P) i))
    (ha : 0 ≤ α) (hlo : ∀ i p, 0 ≤ lo i p) (hlp : ∀ i j p, 0 ≤ lp i j p)
    {R : ℝ} (hS : ∀ d ∉ S, R ≤ lengthRead lo lp d) :
    (∑ out : Finset Out, ‖completeRead a c target h out -
      ∑' d, S.indicator (generatedActualPayload a c target h out) d‖) ≤
        Real.exp (-(α*R)) * r^n := by
  have row := erase_rate lo lp wo wp α ha hlo hlp
    (fun i p => (norm_nonneg _).trans (ho i p))
    (fun i j p => (norm_nonneg _).trans (hp i j p)) rows
  obtain ⟨sw, cost⟩ := complete_rate lo lp a c target h ho hp rows hr budget
  have claim := discard_bound (generatedActualPayload a c target h)
    (lengthRead lo lp) S ha hS (summable_payload a c target h ho hp row hr budget) sw cost
  simpa only [(complete_hasSum a c target h ho hp row hr budget _).tsum_eq] using claim

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.discard_bound
#print axioms XuGap.GroupedPaths.path_tail
