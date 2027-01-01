import ActualAuthorHistoryRegularAssignmentRoot432

/-! Actual author History forced owner-root price from the very same
selected array as the regular receipt. Force anchors are support hits,
not regular single base roots; retain the original protected openG
derivative and actual Orbit label. No replacement by a regular array. -/
noncomputable section
namespace Paper
open YM YM.CF YM.CF.Py YM.CF.Py.Rate YM.CF.Py.Rate.LocalLimit YM.CF.Vale
  YM.CF.Scree YM.CF.Skye YM.CF.Fock YM.CF.Pastry YM.Tree Filter Finset
open scoped BigOperators

theorem History.actualForcedAssignmentRoot432
    {P : Setting} {m : ℕ+} {k : ℕ} (H : History P m k)
    (j : ℕ) (hj : j ≤ k) :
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
          else 0) ≤ P.smallness j := by
  classical
  have hp : Charged (H.month.a j) (H.gluino.Q j) P.K.j
      P.R.L.val P.h (P.smallness j)
      ((H.couplings j).interaction, (H.couplings j).large) :=
    H.small j hj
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
#print axioms Paper.History.actualForcedAssignmentRoot432
