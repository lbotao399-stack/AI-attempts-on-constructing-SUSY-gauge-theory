import AxialCopies.Fan
import PhysicalWindows.Inside

/-! Generate a common lift of both frame patches, connectors and full root walk, centered at its first root. The second root is reached by the walk itself. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
variable {n : ℕ} [NeZero n]

open ActualNativeAxialWitnessGenerator851
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (distance_le distance_self distance_symm distance_add distance_reverse)
variable {B R : ℕ} {b x y : Site n}
open ActualNativeSignedRootedPredictor851 ActualNativePathEdit948
open ActualNativeGroupedPathPrice851 (actualRouteReads stepStoredLink)
variable {e : Link n} {p q : List Step}

open ActualNativeGeneratedFlatGap851
variable {S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
    {F C D : ℕ}

variable {a : PatchGap.Predictor n S T J K I}

theorem crossing_radius (h : a.Length F C) (endpt : endSigned a.start p = a.finish)
    (d : p.length ≤ D) (he : e ∈ a.crossing p) :
    nativeSupDist (anchor a.start) (anchor e.1) ≤ D + 2*F + C := by
  simp only [PatchGap.Predictor.crossing,crossingReads,Finset.mem_union,List.mem_toFinset] at he
  rcases he with ((s|s)|s)|s
  · exact (pair_radius a.l h.left a.b.r s).trans (by omega)
  · have t := SignedRows.route_radius a.start p
    rw [endpt] at t
    exact ((distance_add _ _ _).trans (Nat.add_le_add t (pair_radius a.r h.right a.b.s s))).trans
      (by omega)
  · exact (connector_radius h s).trans (by omega)
  exact (read_radius s).trans (by omega)

theorem crossing_lift (h : a.Length F C) (endpt : endSigned a.start p = a.finish)
    (d : p.length ≤ D) (size : D + 2*F + C ≤ R) (hn : 2*R+1 < n) :
    PhysicalWindows.lifted (lowerCorner a.start R) (a.crossing p) (2*R) :=
  ball_lift hn fun _ he => (crossing_radius h endpt d he).trans size

theorem internal_lift (d : (PhysicalWindows.walk e p q).length ≤ D) (size : D ≤ R)
    (hn : 2*R+1 < n) :
    PhysicalWindows.lifted (lowerCorner x R) (PhysicalWindows.insideReads x e p q) (2*R) :=
  ball_lift hn fun _ he => (read_radius (List.mem_toFinset.mp he)).trans (d.trans size)

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.crossing_radius
#print axioms XuGap.AxialCopies.crossing_lift
#print axioms XuGap.AxialCopies.internal_lift
