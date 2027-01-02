import AxialCopies.Cycle
import AxialCopies.Admit

/-! Every selected fine parent and each retained target avoids output flags. The proof allows a live witness on a different target, including a traversal based at another corner. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (parent distance_le distance_self distance_symm distance_add distance_reverse)
variable {l m : ℕ} [NeZero l] [NeZero m] {o : Index}
    {x y : Site (l*m)} {i j : Fin 4}

open ActualNativeSignedRootedPredictor851 ActualNativeCanonicalLiftPath851
variable {z : Site m}

open PhysicalWindows (Coordinate)
open PatchGap (Label Plaquette Predictor Data oriented loop word linear coord)
variable {H S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]

open PhysicalWindows (activeSet liveLinks near walk)
open PatchGap (Bond price flipCost curlCost)
open Sprint19
variable {a : Geometry H l m S T J K I} {d : Terms H l m} {V : Config m}
    {tree : Finset (Link (l*m))} {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {F C R B : ℕ} {t δ r A D : ℝ} {h : H}
    {e : Link (l*m)} {c : Fin 3}

variable {k : ℝ} {s : Finset (Bond S T I)}
    (q : Admitted a d V seeds h F C R B s t δ r k)

variable {h' : H} {b : Link m}

variable {p p' : Plaquette (l*m)} {M : ℕ}

structure Squares (a : Geometry H l m S T J K I) (M : ℕ) : Prop where
  loops : ∀ j p, traversal (oriented p) (a.traversal j p)
  reach : ∀ j p p', p' ∈ a.target j p →
    nativeSupDist (anchor (cell l m (center l) p.1)) (anchor (cell l m (center l) p'.1)) ≤ M

variable (u : Squares a M)

include u in
theorem square_range (he : e ∈ a.read.square h' p) :
    nativeSupDist (anchor (cell l m (center l) p.1)) (anchor (cell l m (center l) e.1)) ≤ 1 := by
  rw [cell_at,cell_at]
  refine OccupiedCover.parent_distance _ ?_
  change e ∈ PatchGap.possible (a.traversal h' p) at he
  rw [(u.loops h' p).set] at he
  exact (PatchGap.one_away (oriented p) he).trans
    (by rw [one_mul]; exact Nat.pos_of_ne_zero (NeZero.ne l))

include u in
theorem fine_range (he : e ∈ PatchGap.fineReads a.read h' p) :
    nativeSupDist (anchor (cell l m (center l) p.1)) (anchor (cell l m (center l) e.1)) ≤ M+1 := by
  rcases Finset.mem_union.mp he with w|w
  · exact (square_range u w).trans (by omega)
  obtain ⟨y,k,r⟩ := Finset.mem_biUnion.mp w
  exact (distance_add _ _ _).trans (Nat.add_le_add (u.reach h' p y k) (square_range u r))

include q u in
theorem fine_good (margin : (↑(2*M+1):ℝ) ≤ 10*r)
    (he : e ∈ PatchGap.fineReads a.read h' p) (live : e ∈ liveLinks l m (center l) seeds tree r)
    (hp : p' = p ∨ p' ∈ a.target h' p) :
    anchor (cell l m (center l) p'.1) ∉ bad V δ := by
  intro hbad
  have y := (PhysicalWindows.endpoints live (q.flags hbad)).1
  rw [← cell_at] at y
  have k : nativeSupDist (anchor (cell l m (center l) p.1))
      (anchor (cell l m (center l) p'.1)) ≤ M := by
    rcases hp with rfl|g
    · rw [distance_self]; exact Nat.zero_le _
    exact u.reach _ _ _ g
  have f := (distance_add _ _ _).trans
    (Nat.add_le_add ((distance_reverse _ _).trans (fine_range u he)) k)
  exact (not_lt_of_ge ((Nat.cast_le.mpr (f.trans (by omega : M+1+M ≤ 2*M+1))).trans margin)) y

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.Squares
#print axioms XuGap.AxialCopies.square_range
#print axioms XuGap.AxialCopies.fine_range
#print axioms XuGap.AxialCopies.fine_good
