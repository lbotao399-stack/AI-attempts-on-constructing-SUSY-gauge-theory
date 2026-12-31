import ActualAuthorPreparedHistoryCharged432
import ActualAuthorHistoryForcedAssignmentRoot432

/-! Both genuine positive pre-sum root prices on the same selected
Prepared history, retaining original regular and forced rosters.
The tighter bound comes from actual Branch/Parcel, not a changed
physical law or new region. The two budgets are not merged. -/
noncomputable section
namespace Paper
open YM YM.CF YM.CF.Py YM.CF.Py.Rate YM.CF.Py.Rate.LocalLimit YM.CF.Vale
  YM.CF.Scree YM.CF.Skye YM.CF.Fock YM.CF.Pastry YM.Tree Filter Finset
open scoped BigOperators

theorem History.actualPreparedRegularAssignmentRoot432
    {P : Setting} {m : ℕ+} {k : ℕ} (H : History P m k)
    (hPrep : H.steps.Prepared P.P P.delay) (j : ℕ) (hj : j ≤ k) :
    ∃ b : Hub (H.side j) → Finset (Dwell (H.side j)) → ℝ,
      (∀ i z, 0 ≤ b i z) ∧
      (∀ i U, BedP (H.month.a j) U ((H.couplings j).interaction i) i (b i)) ∧
      ∀ x : Seat (H.side j),
        (∑ i : Hub (H.side j), if x = i.val.1 then
          (H.month.a j).mass i.val.2
            (∑ z : Finset (Dwell (H.side j)),
              tariff (H.month.a j) i.val.1 P.h z * b i z)
          else 0) ≤ P.smallness j / 1000 := by
  classical
  have hp : Charged (H.month.a j) (H.gluino.Q j) P.K.j
      P.R.L.val P.h (P.smallness j / 1000)
      ((H.couplings j).interaction, (H.couplings j).large) :=
    H.actualPreparedCharged432 hPrep j hj
  obtain ⟨v,hPress,hRoot⟩ := hp.inc.weight
  choose b hnon hBed hTar using fun i => (hPress i).worth
  refine ⟨b,hnon,hBed,fun x => ?_⟩
  apply le_trans _ (hRoot x)
  apply Finset.sum_le_sum
  intro i hi
  by_cases e : x = i.val.1
  · simp only [if_pos e]
    unfold RG.BudgetPoint.mass
    exact mul_le_mul_of_nonneg_left (hTar i) (Real.exp_pos _).le
  · simp [e]

theorem History.actualPreparedForcedAssignmentRoot432
    {P : Setting} {m : ℕ+} {k : ℕ} (H : History P m k)
    (hPrep : H.steps.Prepared P.P P.delay) (j : ℕ) (hj : j ≤ k) :
    ∃ b : Force (H.side j) → Finset (Dwell (H.side j)) → ℝ,
      (∀ i z, 0 ≤ b i z) ∧
      (∀ i (U : Orbit (H.side j)),
        pingS (H.month.a j).threshold (i.val.1.val.2 \ i.val.2) U.1 →
        ∀ z : Finset (Dwell (H.side j)),
          Signs (H.month.a j) i.val.1.val.1
            (fun v : tangD (H.side j) =>
              crumb (((H.couplings j).large i)
                (RG.increment U.1 (openG (H.month.a j) i.val.2 v), U.2)).val z)
            (b i z)) ∧
      ∀ x : Seat (H.side j),
        (∑ i : Force (H.side j), if x ∈ i.val.1.val.2 then
          (H.month.a j).mass i.val.1.val.2
            (∑ z : Finset (Dwell (H.side j)),
              tariff (H.month.a j) i.val.1.val.1 P.h z * b i z)
          else 0) ≤ P.smallness j / 1000 := by
  classical
  have hp : Charged (H.month.a j) (H.gluino.Q j) P.K.j
      P.R.L.val P.h (P.smallness j / 1000)
      ((H.couplings j).interaction, (H.couplings j).large) :=
    H.actualPreparedCharged432 hPrep j hj
  obtain ⟨v,hForce,hRoot⟩ := hp.dark.weight
  choose b hnon hSigns hTar using fun i => (hForce i).costP
  refine ⟨b,hnon,hSigns,fun x => ?_⟩
  apply le_trans _ (hRoot x)
  apply Finset.sum_le_sum
  intro i hi
  by_cases e : x ∈ i.val.1.val.2
  · simp only [if_pos e]
    unfold RG.BudgetPoint.mass
    exact mul_le_mul_of_nonneg_left (hTar i) (Real.exp_pos _).le
  · simp [e]

end Paper
#print axioms Paper.History.actualPreparedRegularAssignmentRoot432
#print axioms Paper.History.actualPreparedForcedAssignmentRoot432
