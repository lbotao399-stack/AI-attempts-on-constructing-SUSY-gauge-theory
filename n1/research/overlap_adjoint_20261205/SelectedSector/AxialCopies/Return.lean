import AxialCopies.Box
import OriginalActualNativePathEdit948
import SignedRows.RouteRadius

/-! Return along precisely the given tree path. The list of stored positive links is reversed without moving the base of any inverse read. -/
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

def retrace (p : List Step) := p.reverse.map reverseStep

theorem return_length (p : List Step) : (retrace p).length = p.length := by
  simp [retrace]

theorem return_end (x : Site n) (p : List Step) : endSigned (endSigned x p) (retrace p) = x := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih =>
    rw [endSigned,show retrace (s::p) = retrace p ++ [reverseStep s] by simp [retrace],
      endSigned_append,ih,endSigned,cancel_end,endSigned]

theorem read_append (x : Site n) (p q : List Step) :
    pathReads x (p++q) = pathReads x p ++ pathReads (endSigned x p) q := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih => rw [List.cons_append,pathReads,ih,pathReads,endSigned,List.cons_append]

theorem read_back (x : Site n) (s : Step) :
    stepRead (stepEnd x s) (reverseStep s) = stepRead x s := by
  cases s <;> simp [stepRead,stepEnd,reverseStep,retreat_advance]

theorem return_reads (x : Site n) (p : List Step) :
    pathReads (endSigned x p) (retrace p) = (pathReads x p).reverse := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih =>
    rw [endSigned,show retrace (s::p) = retrace p ++ [reverseStep s] by simp [retrace],
      read_append,ih,return_end,pathReads,read_back,pathReads,pathReads,List.reverse_cons]

theorem stored (x : Site n) (p : List Step) : pathReads x p = actualRouteReads x p := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih =>
    rw [pathReads,actualRouteReads,ih]
    cases s <;> rfl

theorem read_radius (h : e ∈ pathReads x p) :
    nativeSupDist (anchor x) (anchor e.1) ≤ p.length :=
  (SignedRows.link_radius _ _ _ (by rwa [← stored])).1

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.retrace
#print axioms XuGap.AxialCopies.return_length
#print axioms XuGap.AxialCopies.return_end
#print axioms XuGap.AxialCopies.read_append
#print axioms XuGap.AxialCopies.read_back
#print axioms XuGap.AxialCopies.return_reads
#print axioms XuGap.AxialCopies.stored
#print axioms XuGap.AxialCopies.read_radius
