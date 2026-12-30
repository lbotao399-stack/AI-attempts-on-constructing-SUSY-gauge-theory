import SignedRows.LocalData
import SignedRows.SeriesIdentity
import GroupedPaths.EndBlocks

/-! A single measurable series keeps the actual walks through arbitrary powers, either block restriction and the unit complement. -/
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

theorem localData.upper {D : Paths Ω α (I ⊕ J) K} (u : localData U (Sum.elim X Y) Z D) :
    localData U X Z D.upper :=
  ⟨fun i => u.walks (.inl i),fun i => u.meas (.inl i)⟩

theorem localData.lower {D : Paths Ω α (I ⊕ J) K} (u : localData U (Sum.elim X Y) Z D) :
    localData U Y Z D.lower :=
  ⟨fun i => u.walks (.inr i),fun i => u.meas (.inr i)⟩

variable [DecidableEq I] {E : Paths Ω α I I}

theorem localData.complement (u : localData U X X E) :
    localData U X X (Paths.unit.add (E.scale (-1))) := localData.unit.add (u.scale _)

variable [Fintype I]

theorem localData.power (u : localData U X X E) (k : ℕ) :
    localData U X X (E.power k) := by
  induction k with
  | zero => exact localData.unit
  | succ k ih => exact u.mul ih

theorem localData.series (u : localData U X X E) {r : I → ℝ} {q : ℝ}
    (h : weighted E.price r r q) (lt : q < 1) :
    localData U X X (seriesPaths h lt) :=
  ⟨series_routes h lt u.walks,fun i j p => (u.power p.1).meas i j p.2⟩

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.localData.upper
#print axioms XuGap.SignedRows.localData.lower
#print axioms XuGap.SignedRows.localData.complement
#print axioms XuGap.SignedRows.localData.power
#print axioms XuGap.SignedRows.localData.series
