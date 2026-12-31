import AxialCopies.Tiles
import PhysicalWindows.Delay
import PhysicalWindows.Restriction

/-! No local gap premise remains. The lower bound holds for the complete selected Gram at arbitrary frozen offsets, with the whole parent retained even at an accidental coefficient zero. -/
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

variable (u : Controls a d V seeds h F C R B t δ r A D)

variable {X : Type} {W : Windows X (Coordinate (l*m))} (p : Paths l m tree)
    (mask : W.active = activeSet (liveLinks l m (center l) seeds tree r))

open ActualSelectedGramWindowBinding851 ActualFullGramEnergy851
open PhysicalWindows (delay lower keep held frozen)
include u p mask in
theorem tiles (z : Coordinate (l*m)) (hz : z ∈ activeSet (liveLinks l m (center l) seeds tree r)) :
    PatchGap.Tile W (entries a d V) a.atRow (copied l (center l) V)
      (2*R) F C (8*l+1) (8*(2*R)+1) A D t z := by
  have w := (Finset.mem_product.mp hz).1
  by_cases k : crosses l m (center l) z.1.1 z.1.2
  · exact crossing u p mask w k z.2
  exact internal u p mask w k z.2

variable [Fintype H]

include u p mask in
theorem lower_bound (offset : Coordinate (l*m) → ℝ)
    (ht : 0 ≤ t) (small : t ≤ delay (2*R) F C (8*l+1) (8*(2*R)+1) D) :
    (fullSelectedGram W (keep (liveLinks l m (center l) seeds tree r) (PatchGap.potential a.read)
      (held (frozen l m (center l) seeds tree r) offset (PatchGap.rows (entries a d V)))) -
        lower (2*R) F C (8*l+1) (8*(2*R)+1) A •
          (1 : Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)).PosSemidef := by
  classical
  have hn : 1 < l*m := by have := u.period_fine; omega
  have colors : PhysicalWindows.colors W.active := by
    rw [mask]
    exact PhysicalWindows.selected_colors _
  refine PhysicalWindows.full_lower hn colors (a := a.atRow ∘ Subtype.val) ?_
    (PhysicalWindows.absorb ht small)
  intro z hz
  rw [mask] at hz
  exact (tiles u p mask z hz).patch.restrict mask (possible a d V)

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.tiles
#print axioms XuGap.AxialCopies.lower_bound
