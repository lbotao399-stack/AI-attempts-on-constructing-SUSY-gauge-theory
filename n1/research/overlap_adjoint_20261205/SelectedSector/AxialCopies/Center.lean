import AxialCopies.Cell
import AxialCopies.Return

/-! For the prescribed odd block, recover the fine site from its physical root and its signed displacement. Coordinates at the negative edge use the same half width as at the positive edge. -/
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

def center (l : ℕ) : Index := fun _ => ((l/2:ℕ):ℤ)

def root (l : ℕ) [NeZero l] (z : Site m) : Site (l*m) :=
  site (fun i => (((l:ℤ)*(anchor z i).val:ℤ) : ZMod (l*m)))

def shift (l m : ℕ) (x : Site (l*m)) : Index :=
  fun i => ((Guarded.offset l m (center l) (anchor x) i).val:ℤ) - center l i

theorem root_at (l : ℕ) [NeZero l] (z : Site m) (i : Fin 4) :
    anchor (root l z) i = (((l:ℤ)*(anchor z i).val:ℤ) : ZMod (l*m)) := by
  rw [root,grid]

omit [NeZero m] in
theorem half_bound (odd : l = 2*(l/2)+1) (x : Site (l*m)) (i : Fin 4) :
    |shift l m x i| ≤ ((l/2:ℕ):ℤ) := by
  have t := ZMod.val_lt (Guarded.offset l m (center l) (anchor x) i)
  rw [shift,center,abs_le]
  omega

theorem decomposition (x : Site (l*m)) :
    torusShift (anchor (root l (cell l m (center l) x))) (shift l m x) = anchor x := by
  funext i
  rw [torusShift,root_at,cell_at,shift,Int.cast_sub,Int.cast_natCast]
  have h := Guarded.recover_site (center l) (anchor x) i
  rw [OccupiedCover.corner,Int.cast_sub] at h
  refine Eq.trans ?_ h
  abel

theorem root_distance (odd : l = 2*(l/2)+1) (x : Site (l*m)) :
    nativeSupDist (anchor (root l (cell l m (center l) x))) (anchor x) ≤ l/2 :=
  distance_le (decomposition x) (half_bound odd x)

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.center
#print axioms XuGap.AxialCopies.root
#print axioms XuGap.AxialCopies.shift
#print axioms XuGap.AxialCopies.root_at
#print axioms XuGap.AxialCopies.half_bound
#print axioms XuGap.AxialCopies.decomposition
#print axioms XuGap.AxialCopies.root_distance
