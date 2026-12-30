import SignedRows.GaugeReading
import SignedRows.RoutedMatrices

/-! The actual connected read property and measurability are propagated together. A cancellation in a product is never used to prove measurability of its summands. -/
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

structure localData (U : Ω → Config m) (X : I → Site m) (Y : J → Site m)
    (A : Paths Ω α I J) : Prop where
  walks : routes U X Y A
  meas : pathMeasurable A

theorem localData.mul [Fintype J] (a : localData U X Y A) (b : localData U Y Z C) :
    localData U X Z (A.mul C) :=
  ⟨a.walks.mul b.walks, fun i k p =>
    (a.meas i p.1 p.2.1).mul (b.meas p.1 k p.2.2)⟩

theorem localData.scale (a : localData U X Y A) (z : ℂ) : localData U X Y (A.scale z) :=
  ⟨a.walks.scale z,fun i j p => (a.meas i j p.2).const_mul z⟩

theorem localData.add (a : localData U X Y A) (b : localData U X Y B) :
    localData U X Y (A.add B) := by
  refine ⟨a.walks.add b.walks,?_⟩
  rintro i j (p|p)
  · exact a.meas i j p
  · exact b.meas i j p

theorem localData.transpose (a : localData U X Y A) : localData U Y X A.transpose :=
  ⟨a.walks.transpose,fun j i => a.meas i j⟩

theorem localData.adjoint (a : localData U X Y A) : localData U Y X A.adjoint :=
  ⟨a.walks.adjoint,fun j i p => continuous_star.measurable.comp (a.meas i j p)⟩

theorem localData.cols {D : Paths Ω α I K} (a : localData U X Y A) (d : localData U X Z D) :
    localData U X (Sum.elim Y Z) (A.cols D) := by
  refine ⟨a.walks.cols d.walks,?_⟩
  rintro i (j|k)
  · exact a.meas i j
  · exact d.meas i k

theorem localData.rows {D : Paths Ω α K J} (a : localData U X Y A) (d : localData U Z Y D) :
    localData U (Sum.elim X Z) Y (A.rows D) :=
  (a.transpose.cols d.transpose).transpose

theorem localData.zero : localData U X Y (Paths.zero : Paths Ω α I J) :=
  ⟨routes.zero,fun _ _ p => nomatch p⟩

theorem localData.unit [DecidableEq I] : localData U X X (Paths.unit : Paths Ω α I I) := by
  refine ⟨routes.unit,?_⟩
  intro i j
  by_cases e : i = j
  · rw [show (Paths.unit : Paths Ω α I I).get i j = Entry.constant Ω α 1 from if_pos e]
    exact fun _ => measurable_const
  rw [show (Paths.unit : Paths Ω α I I).get i j = Entry.empty Ω α from if_neg e]
  exact fun p => nomatch p

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.localData
#print axioms XuGap.SignedRows.localData.mul
#print axioms XuGap.SignedRows.localData.scale
#print axioms XuGap.SignedRows.localData.add
#print axioms XuGap.SignedRows.localData.transpose
#print axioms XuGap.SignedRows.localData.adjoint
#print axioms XuGap.SignedRows.localData.cols
#print axioms XuGap.SignedRows.localData.rows
#print axioms XuGap.SignedRows.localData.zero
#print axioms XuGap.SignedRows.localData.unit
