import SignedRows.LocalData

/-! Physical lifted lines and grouped color differences meet both the support and measurability conditions on the original field. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativePathEdit948 ActualNativeCanonicalLiftPath851 ActualNativeGroupedPathPrice851
  ActualCanonicalCovariantProduct851 ActualStoredFaceSelectorPrice851
open ActualNativeFaceSelectorBall851 hiding Site
variable {m : ℕ} [NeZero m]
variable {Ω I J K : Type} [MeasurableSpace Ω] {α : ℝ} {U : Ω → Config m}
  {X : I → Site m} {Y : J → Site m} {Z : K → Site m}
  {A B : Paths Ω α I J} {C : Paths Ω α J K}

variable (h : ∀ l, MeasurableEntries (fun x => fundamental (U x l))) {δ : ℝ}

include h in
theorem local_lines (F : LiftTable α X Y) :
    localData U (fun i => X i.1) (fun j => Y j.1) (F.lines U) :=
  ⟨route_lines _,fun i j w => (measured_route h (X i.1) (canonicalRoute w) i.2 j.2).const_mul _⟩

include h in
theorem local_errors [Fintype J] (F : LiftTable α X Y) (G : LiftTable α Y Z)
    (hw : WeakChart U δ) :
    localData U (fun i => X i.1) (fun k => Z k.1) (F.error G hw) := by
  refine ⟨route_errors _ _ _,?_⟩
  rintro i k ⟨j,v,w⟩
  exact ((measured_route h (X i.1) (canonicalRoute v ++ canonicalRoute w) i.2 k.2).sub
    (measured_route h (X i.1) (canonicalRoute (v+w)) i.2 k.2)).const_mul _

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.local_lines
#print axioms XuGap.SignedRows.local_errors
