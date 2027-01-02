import LocalRatios.Kept

/-! The tagged fine and noise incidence ranges follow from the actual plaquette targets, all lifted bonds and their extra selector reads. -/
namespace XuGap.LocalRatios
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (distance_add distance_reverse parent_distance)
open AxialCopies (Geometry Admitted Terms Bonds Squares copied)
open PatchGap (Label Bond potential rows)
open PhysicalWindows (cell Coordinate activeSet liveLinks keep held)
open ActualSelectedGramWindowBinding851 Sprint19
open Step17Source.Occupied.Marked
open SourceWeights (Kernels)
open scoped Matrix.Norms.Operator
variable {l m r : ℕ} [NeZero l] [NeZero m]
  {H S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
  {a : Geometry H l m S T J K I} {d : Terms H l m} {V : Config m}
  {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
  {F C R B M cut : ℕ} {t δ σ r₀ k d₀ v : ℝ} {h : H} {s : Finset (Bond S T I)}
  {G : Kernels H l m}

theorem width (ad : Admitted a d V seeds h F C R B s t δ r₀ k)
    (bs : Bonds a F C R s) (sq : Squares a M) (hr : 2*(M+1)+B ≤ r) :
    Width (cell l m (AxialCopies.center l)) r (potential a.read) := by
  rintro ⟨i,⟨p,j,c⟩|⟨b,c⟩⟩ x y hx hy
  · have z := AxialCopies.fine_range (e:=x.1) (h':=i) (p:=p) sq hx
    have w := AxialCopies.fine_range (e:=y.1) (h':=i) (p:=p) sq hy
    rw [AxialCopies.cell_at,AxialCopies.cell_at] at z w
    exact ((distance_add _ _ _).trans
      (Nat.add_le_add ((distance_reverse _ _).trans z) w)).trans (by omega)
  have z := AxialCopies.read_bound (e:=x.1) (h':=i) (b:=b) ad bs hx
  have w := AxialCopies.read_bound (e:=y.1) (h':=i) (b:=b) ad bs hy
  have q := (distance_add _ _ _).trans (Nat.add_le_add ((distance_reverse _ _).trans z) w)
  exact (parent_distance (b:=B) (AxialCopies.center l) (q.trans (by have := ad.range; omega))).trans
    (by omega)

end
end XuGap.LocalRatios
#print axioms XuGap.LocalRatios.width
