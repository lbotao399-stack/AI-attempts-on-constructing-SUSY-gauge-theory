import AxialCopies.Admit

/-! The original weighted positive channel supplies the lower bound for the full stack. The other orientations and the transported component remain in the Gram. -/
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

open ActualSelectedGramWindowBinding851 ActualFullGramEnergy851
open PhysicalWindows (delay lower keep held frozen)

def floor (l R F C : ℕ) (d : Terms H l m) (h : H) :=
  lower (2*R) F C (8*l+1) (8*(2*R)+1) (inversePrice d h)

omit [NeZero l] [NeZero m] in
theorem floor_range : 0 < floor l R F C d h ∧ floor l R F C d h < 1 :=
  PhysicalWindows.lower_range

include q in
theorem gap [Fintype H] {X : Type} {W : Windows X (Coordinate (l*m))}
    (p : Paths l m tree) (mask : W.active = activeSet (liveLinks l m (center l) seeds tree r))
    (offset : Coordinate (l*m) → ℝ) :
    (fullSelectedGram W (keep (liveLinks l m (center l) seeds tree r) (PatchGap.potential a.read)
      (held (frozen l m (center l) seeds tree r) offset (PatchGap.rows (entries a d V)))) -
        floor l R F C d h •
          (1 : Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)).PosSemidef :=
  lower_bound q.controls p mask offset q.pos.le (q.small.trans (min_le_right _ _))

include q in
theorem positive_range : 0 ≤ r := by
  have u := q.margin
  linarith [show (0:ℝ) ≤ ↑(9*B:ℕ) by positivity]

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.floor
#print axioms XuGap.AxialCopies.floor_range
#print axioms XuGap.AxialCopies.gap
#print axioms XuGap.AxialCopies.positive_range
