import ActualAuthorHistoryRegularAssignmentRoot432

/-! Stronger /1000 budget on the actual prepared branch, not arbitrary
History data. The preparation certificate pins the same prescription,
actual fixed beta solution and all chargeLevel arrays. -/
noncomputable section
namespace Paper
open YM YM.CF YM.CF.Py YM.CF.Py.Rate YM.CF.Py.Rate.LocalLimit YM.CF.Vale
  YM.CF.Scree YM.CF.Skye YM.CF.Fock YM.Tree Filter Finset
open scoped BigOperators

/-- The stored history may retain only the weaker dleaf budget.
On a genuine Prepared history, recover the original stronger
certified all-stage coefficient price, with the same concrete arrays,
not a separately selected representative. -/
theorem History.actualPreparedCharged432
    {P : Setting} {m : ℕ+} {k : ℕ} (H : History P m k)
    (hp : H.steps.Prepared P.P P.delay) (j : ℕ) (hj : j ≤ k) :
    Charged (H.month.a j) (H.gluino.Q j) P.K.j P.R.L.val P.h
      (P.smallness j / 1000)
      ((H.couplings j).interaction, (H.couplings j).large) := by
  obtain ⟨a,b,s,e⟩ := hp
  have hs := a.charged P.H s.toRealQ j hj
  unfold History.couplings
  dsimp only
  rw [e.gramZ]
  exact hs

end Paper
#print axioms Paper.History.actualPreparedCharged432
