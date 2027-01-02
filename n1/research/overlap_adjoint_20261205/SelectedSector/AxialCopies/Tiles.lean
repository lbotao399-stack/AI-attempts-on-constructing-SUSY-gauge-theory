import AxialCopies.Square

/-! Construct both local alternatives at the same physical corner. Internal paths close at one root. A crossing ends at the forward neighbor and reads precisely its actual noise row. -/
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

include u p mask in
theorem internal (he : e ∈ liveLinks l m (center l) seeds tree r)
    (k : ¬crosses l m (center l) e.1 e.2) (c : Fin 3) :
    PatchGap.Tile W (entries a d V) a.atRow (copied l (center l) V)
      (2*R) F C (8*l+1) (8*(2*R)+1) A D t (e,c) := by
  have v := p.end_back (advance e.1 e.2)
  rw [source,cell_advance,if_neg k] at v
  refine .within (u.square he c) (lowerCorner (source l m e.1) R) (source l m e.1)
    (p.route e.1) (p.back (advance e.1 e.2)) (p.reach _) v ?_ ?_ (p.length e) ?_
  · rw [mask]; exact p.off _
  · rw [mask]; exact p.return_off _
  exact internal_lift (p.length e) (by have := u.size; omega) u.period_fine

include u p mask in
theorem crossing (he : e ∈ liveLinks l m (center l) seeds tree r)
    (k : crosses l m (center l) e.1 e.2) (c : Fin 3) :
    PatchGap.Tile W (entries a d V) a.atRow (copied l (center l) V)
      (2*R) F C (8*l+1) (8*(2*R)+1) A D t (e,c) := by
  let b := bond l m e
  let q := a.bond h b
  have v : q.start = source l m e.1 := u.start _
  have w : q.finish = source l m (advance e.1 e.2) := u.finish k
  have rgt : ((PatchGap.noiseFactor (entries a d V) h)⁻¹)^2 ≤ A^2 := by
    change ((-(d.channel h * d.noise h))⁻¹)^2 ≤ A^2
    rw [inv_neg,neg_sq]
    exact u.right
  refine .across (p := q) (Q := predict q) (u.square he c) h b (neg_ne_zero.mpr u.noise) rgt ?_
    (minimizing _ _) (u.lengths b) (u.inside b) (u.connector b) (u.anchor_bond e c)
    (lowerCorner q.start R) (p.route e.1) (p.back (advance e.1 e.2)) ?_ ?_ ?_ ?_ (p.length e) ?_
  · intro i z
    rw [noise_row a d V u.positive b]
  · rw [v,p.reach]
  · rw [w,p.end_back]
  · rw [mask,v]; exact p.off _
  · rw [mask]; exact p.return_off _
  apply crossing_lift (u.lengths b) _ (p.length e) u.size u.period_fine
  rw [v,w,p.end_walk]

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.internal
#print axioms XuGap.AxialCopies.crossing
