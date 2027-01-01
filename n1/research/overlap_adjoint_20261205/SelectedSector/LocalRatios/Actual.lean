import LocalRatios.Slice

/-! The physical Gram, covariance and defect have finite ranges. Every ratio coefficient is determined by the incident row data and decisions on its fifteen-radius union. -/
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
variable [Fintype H] {ι ι' : Type}
variable (x : Slice a G cut δ σ r₀ ι) (y : Slice a G cut δ σ r₀ ι')
  {h' : H} (u : Admits x h F C R B s t k d₀ v)
  (w : Admits y h' F C R B s t k d₀ v) (bs : Bonds a F C R s) (sq : Squares a M)
  (hr : 2*(M+1)+B ≤ r)
  {L : Type} (loc : L ↪ Coordinate (l*m)) (q : RatioLabel (Coordinate (l*m)) L)

include u bs sq hr in
theorem band {hp : 0 ≤ (r:ℝ)} :
    let π := cell l m (AxialCopies.center l)
    let O := PhysicalWindows.roster l m r hp
    let A := fullSelectedGram x.W x.literal
    Range π r A ∧ Range π r (ActualPhysicalWindowResidual851.actualSymCovariance A O) ∧
      Range π (r+r) (A * ActualPhysicalWindowResidual851.actualSymCovariance A O - 1) := by
  have b : Range (cell l m (AxialCopies.center l)) r (fullSelectedGram x.W x.literal) := by
    rw [untag x u bs]
    have v := gram_range (W:=x.table.W) _ x.table.possible (width u.selected bs sq hr)
    have e := congrArg (Range (cell l m (AxialCopies.center l)) r) x.table.gram
    exact e.mpr v
  have j : Windows (cell l m (AxialCopies.center l)) r (PhysicalWindows.roster l m r hp) :=
    fun _ _ => patch _ (by omega)
  exact ⟨b,covariance_range _ j,propagation _ j b⟩

include u w bs sq hr in
theorem actual (le : r₀ ≤ r) {hp : 0 ≤ (r:ℝ)}
    (agree : Local x.table y.table (RatioSupport.support (cell l m (AxialCopies.center l)) 15 r loc q)) :
    Preserved (PhysicalWindows.roster l m r hp)
      (fullSelectedGram x.W x.literal) (fullSelectedGram y.W y.literal)
      (fullSelectedSource x.W x.literal) (fullSelectedSource y.W y.literal) loc q := by
  rw [untag x u bs,untag y w bs]
  exact kept x.table y.table agree (by omega) le (width u.selected bs sq hr) loc q
    (Finset.Subset.refl _)

end
end XuGap.LocalRatios
#print axioms XuGap.LocalRatios.band
#print axioms XuGap.LocalRatios.actual
