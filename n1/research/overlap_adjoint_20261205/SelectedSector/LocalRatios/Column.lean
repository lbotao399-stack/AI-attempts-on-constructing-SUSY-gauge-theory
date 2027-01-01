import LocalRatios.Neighborhood

/-! Restriction precedes the inverse. Entire inverse columns, including exterior zeros, are unchanged by altering distant Gram rows. -/
namespace XuGap.LocalRatios
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
open Matrix ActualPhysicalWindowResidual851 ActualPrincipalGramSpectral851 ActualSelectedWindowMean851
variable {G : Type} {m r : ℕ} [NeZero m] (π : G → Site m) {i j k : G} {a b : ℕ}
  {O : NativeWindowRoster G} {A A' : Matrix G G ℝ} {s s' : G → ℝ}
  (w : Windows π r O) (v : Range π r A)
include w in
theorem compressed [DecidableEq G] (e : Agree π r A A' i) (u : ℝ) :
    actualLocalGram A O u i = actualLocalGram A' O u i := by
  ext x y
  change A x.val y.val + _ = A' x.val y.val + _
  rw [e _ (w _ _ x.property)]

include w in
theorem column [DecidableEq G] (e : Agree π r A A' i) (u : ℝ) (j : G) :
    actualRtilde A O u j i = actualRtilde A' O u j i := by
  simp only [actualRtilde,compressed π w e]

include w in
theorem outside [DecidableEq G] (h : ¬ near π r i j) (u : ℝ) :
    actualRtilde A O u j i = 0 :=
  actualExteriorColumn A O u i j fun z => h (w _ _ z)

theorem restrict (p : near π a i k) (e : Agree π (a+b) A A' i) :
    Agree π b A A' k := fun _ h => e _ (plus π p h)

end
end XuGap.LocalRatios
#print axioms XuGap.LocalRatios.compressed
#print axioms XuGap.LocalRatios.column
#print axioms XuGap.LocalRatios.outside
#print axioms XuGap.LocalRatios.restrict
