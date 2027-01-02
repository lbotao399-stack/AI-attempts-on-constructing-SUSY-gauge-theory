import LocalRatios.Column

/-! A whole row of the symmetrized covariance uses two radii. The transposed mean reads the force in the original window. -/
namespace XuGap.LocalRatios
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
open Matrix ActualPhysicalWindowResidual851 ActualPrincipalGramSpectral851 ActualSelectedWindowMean851
variable {G : Type} {m r : ℕ} [NeZero m] (π : G → Site m) {i j k : G} {a b : ℕ}
  {O : NativeWindowRoster G} {A A' : Matrix G G ℝ} {s s' : G → ℝ}
  (w : Windows π r O) (v : Range π r A)
variable [DecidableEq G]

include w in
theorem covariance (e : Agree π (r+r) A A' i) (j : G) :
    actualSymCovariance A O i j = actualSymCovariance A' O i j := by
  have h := column π w (restrict π (same π i r) e) 0 j
  simp only [actualSymCovariance,Matrix.smul_apply,Matrix.add_apply,transpose_apply,h]
  by_cases p : near π r i j
  · rw [column π w (restrict π p e)]
  rw [outside π w (reverse_near p),outside π w (reverse_near p)]
  where
    reverse_near (p : ¬ near π r i j) : ¬ near π r j i := fun q => p (reverse π q)

include w in
theorem covariance_range : Range π r (actualSymCovariance A O) := by
  intro i j p
  have h : ¬ near π r j i := fun q => p (reverse π q)
  simp only [actualSymCovariance,Matrix.smul_apply,Matrix.add_apply,transpose_apply,
    outside π w p,outside π w h,zero_add,smul_zero]

include w in
theorem mean [Fintype G] (e : Agree π r A A' i) (f : ∀ j, near π r i j → s j = s' j) :
    actualFullMean A O s i = actualFullMean A' O s' i := by
  simp only [actualFullMean,Matrix.mulVec,dotProduct,Matrix.neg_apply,transpose_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases p : near π r i j
  · rw [column π w e, f j p]
  rw [outside π w p,outside π w p,neg_zero,zero_mul,zero_mul]

end
end XuGap.LocalRatios
#print axioms XuGap.LocalRatios.covariance
#print axioms XuGap.LocalRatios.covariance_range
#print axioms XuGap.LocalRatios.mean
