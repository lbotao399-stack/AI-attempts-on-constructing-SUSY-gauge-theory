import LocalRatios.Symmetric

/-! Finite propagation of the symmetrized defect and the exact linear residual. Only one Gram range hypothesis is needed for comparing two data sets. -/
namespace XuGap.LocalRatios
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
open Matrix ActualPhysicalWindowResidual851 ActualPrincipalGramSpectral851 ActualSelectedWindowMean851
variable {G : Type} {m r : ℕ} [NeZero m] (π : G → Site m) {i j k : G} {a b : ℕ}
  {O : NativeWindowRoster G} {A A' : Matrix G G ℝ} {s s' : G → ℝ}
  (w : Windows π r O) (v : Range π r A)
variable [DecidableEq G] [Fintype G]

include w v in
theorem defect (e : Agree π (r+(r+r)) A A' i) (j : G) :
    (A*actualSymCovariance A O - 1) i j = (A'*actualSymCovariance A' O - 1) i j := by
  simp only [Matrix.sub_apply,Matrix.mul_apply]
  refine congrArg (· - _) (Finset.sum_congr rfl fun k _ => ?_)
  rw [← e _ (same _ _ _) k]
  by_cases h : near π r i k
  · rw [covariance π w (restrict π h e)]
  rw [v _ _ h,zero_mul,zero_mul]

include w v in
theorem linear (e : Agree π (r+(r+r)) A A' i)
    (f : ∀ k, near π (r+r) i k → s k = s' k) :
    (A *ᵥ actualFullMean A O s + s) i = (A' *ᵥ actualFullMean A' O s' + s') i := by
  rw [Pi.add_apply,Pi.add_apply,f _ (same _ _ _)]
  refine congrArg (· + s' i) (Finset.sum_congr rfl fun k _ => ?_)
  dsimp only
  rw [← e _ (same _ _ _) k]
  by_cases h : near π r i k
  · have u : Agree π r A A' k :=
      fun j p => e _ (mono π (plus π h p) (by omega))
    rw [mean π w u (fun _ p => f _ (plus π h p))]
  rw [v _ _ h,zero_mul,zero_mul]

include w v in
theorem propagation : Range π (r+r) (A*actualSymCovariance A O - 1) := by
  intro i j p
  have h : i ≠ j := fun h => p (h ▸ same π i _)
  rw [Matrix.sub_apply,Matrix.one_apply_ne h,sub_zero,Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases d : near π r i k
  · rw [covariance_range π w k j (fun hj => p (plus π d hj)),mul_zero]
  rw [v _ _ d,zero_mul]

end
end XuGap.LocalRatios
#print axioms XuGap.LocalRatios.defect
#print axioms XuGap.LocalRatios.linear
#print axioms XuGap.LocalRatios.propagation
