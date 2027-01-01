import Paper.Step13

/-! Actual installed author history, regular positive assignment root receipt.
Uses literal current History.couplings, not a new fitted RegBudget.
No old MID law or native replay claim. -/
noncomputable section
namespace Paper
open YM YM.CF YM.CF.Py YM.CF.Py.Rate YM.CF.Py.Rate.LocalLimit YM.CF.Vale
  YM.CF.Scree YM.CF.Skye YM.CF.Fock YM.Tree Filter Finset
open scoped BigOperators

/-- The same actual selected array in the author's history has one
simultaneous nonnegative witness for every physical Hub and every
ordered finite basis subset. At a physical root the full pre-sum
tariff of these witnesses fits exactly the existing smallness
budget. No extra channel, volume or endpoint factor. -/
theorem History.actualRegularAssignmentRoot432
    {P : Setting} {m : ℕ+} {k : ℕ} (H : History P m k)
    (j : ℕ) (hj : j ≤ k) :
    ∃ b : Hub (H.side j) → Finset (Dwell (H.side j)) → ℝ,
      (∀ i z, 0 ≤ b i z) ∧
      (∀ i U, BedP (H.month.a j) U ((H.couplings j).interaction i) i (b i)) ∧
      ∀ x : Seat (H.side j),
        (∑ i : Hub (H.side j), if x = i.val.1 then
          (H.month.a j).mass i.val.2
            (∑ z : Finset (Dwell (H.side j)),
              tariff (H.month.a j) i.val.1 P.h z * b i z)
          else 0) ≤ P.smallness j := by
  classical
  have hp : Charged (H.month.a j) (H.gluino.Q j) P.K.j
      P.R.L.val P.h (P.smallness j)
      ((H.couplings j).interaction, (H.couplings j).large) :=
    H.small j hj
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

end Paper
#print axioms Paper.History.actualRegularAssignmentRoot432
