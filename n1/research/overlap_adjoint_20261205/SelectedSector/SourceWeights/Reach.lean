import SourceWeights.Subtraction

/-! The live witness may be an extra predictor read or any retained target edge. Use the full geometric potential, even when a coefficient vanishes. -/
namespace XuGap.SourceWeights
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open LocalRows (tau Jet)
open PatchGap (rot adj coord)
open TreeSlice (travel)
open FrozenLog (angular)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N P : ℕ} {x : E} {t D A B W α ρ : ℝ} {f g : E → ℝ}
    {m n l : ℕ} [NeZero m] [NeZero n] [NeZero l] {u v : E → SU2}
    {U : E → Config n} {z : Site n} {p : List Step}

variable (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)

open AxialCopies (center cell copied)
open HeldChart (left)
open LocalRows (tau_nn tau_move)
variable {L : Link m → E →L[ℝ] (Fin 3 → ℝ)} {V : Config m}
    {o : ActualNativeFaceSelectorBall851.Site m} (hw : 0 ≤ W) (le : ∀ e, ‖L e‖ ≤ W*tau P o e.1)

variable {loc : Site n → Site m} (proj : Projects loc) (vel : Carries N x t D P o loc U)
    {y : Site m} {r : ℕ}

open WindowJets (marked)
open WickJets (priced)
variable {cut : ℕ} {b : Site m} (hρ : 0 < ρ)

open AxialCopies (Geometry Terms Admitted Bonds Squares entries)
open PhysicalWindows (Coordinate liveLinks parents keep held)
open PatchGap (Bond Data Plaquette potential rows oriented)
variable {H S T J K I : Type}
    [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
    {a : Geometry H l m S T J K I} {d : Terms H l m}
    {tree live : Finset (Link (l*m))} {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {F C R B₀ M : ℕ} {s : Finset (Bond S T I)} {k δ r₀ w : ℝ} {h i : H}
    {e : Link m} {q q' : Plaquette (l*m)} {c : Fin 3} {j : Fin 2}
    {X : E → Data H (l*m) m} {Z : ℝ}

variable (ad : Admitted a d V seeds h F C R B₀ s t δ r₀ k)
    (bs : Bonds a F C R s) (sq : Squares a M) {σ : ℝ} {u : Link (l*m)}

include ad bs in
theorem bond_reach (he : u ∈ a.read.bond i e) :
    dist (bondSite a i e) (cell l m (center l) u.1) ≤ (B₀:ℝ)+1 := by
  have k := AxialCopies.read_bound ad bs he
  rw [bs.start] at k
  have d : nativeSupDist (anchor e.1) (anchor (cell l m (center l) u.1)) ≤ B₀ := by
    rw [← AxialCopies.root_cell (l := l) ad.odd e.1,AxialCopies.cell_at,AxialCopies.cell_at]
    exact OccupiedCover.parent_distance _ (k.trans (by have := ad.range; omega))
  have t := (OccupiedCover.distance_add _ _ _).trans (Nat.add_le_add (bond_shift a i e) d)
  rw [add_comm] at t
  unfold dist
  exact_mod_cast t

include sq in
theorem fine_reach (he : u ∈ PatchGap.fineReads a.read i q) :
    dist (faceSite a i q) (cell l m (center l) u.1) ≤ (M:ℝ)+2 := by
  have k := (OccupiedCover.distance_add _ _ _).trans
    (Nat.add_le_add (face_shift sq i q) (AxialCopies.fine_range sq he))
  unfold dist
  exact_mod_cast (k.trans (by omega : 1+(M+1) ≤ M+2))

include ad in
theorem live_clear (hv : u ∈ liveLinks l m (center l) seeds tree r₀)
    (reach : dist y (cell l m (center l) u.1) ≤ A) (margin : A+B ≤ 10*r₀) :
    Safe V δ y B := by
  intro b hb f
  refine TreeSlice.separate hv (p := b) ?_ (ad.flags f)
  rw [dist_swap] at reach
  exact (triangle _ y b).trans ((add_le_add reach hb).trans margin)

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.bond_reach
#print axioms XuGap.SourceWeights.fine_reach
#print axioms XuGap.SourceWeights.live_clear
