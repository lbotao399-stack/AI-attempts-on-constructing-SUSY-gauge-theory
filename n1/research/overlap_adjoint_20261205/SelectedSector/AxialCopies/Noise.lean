import AxialCopies.Mismatch

/-! Each selected noise offset before the supplied subtraction has one explicit small factor, uniformly over the finite template set, including the inverse bond. -/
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

variable (v : Bonds a F C R s)
    (he : e ∈ a.read.bond h' b) (live : e ∈ liveLinks l m (center l) seeds tree r)
open scoped Matrix.Norms.Operator

def meanCeiling (s : Finset (Bond S T I)) (N : ℕ) := ∑ p ∈ s, meanCost p N

theorem mean_le {p : Bond S T I} (hp : p ∈ s) (N : ℕ) : meanCost p N ≤ meanCeiling s N :=
  Finset.single_le_sum (f := fun b => meanCost b N) (fun i _ => meanCost_nn i N) hp

include q v he live in
theorem output_chord :
    chord (output a V h' b) ≤
      (conversion + meanCeiling s (max F C) * price (max F C)) * (16*B*δ) := by
  let g := axial V (lowerCorner (cell l m (center l) e.1) B)
  let z := frame l (center l) V e.1 B
  let p := a.bond h' b
  have r₀ : z p.start = g b.1 := by
    rw [show p.start = _ from v.start h' b]
    simp only [z,frame,extended,Function.comp_apply,root_cell q.odd,g]
  have r₁ : z p.finish = g (advance b.1 b.2) := by
    rw [show p.finish = _ from v.finish h' b]
    simp only [z,frame,extended,Function.comp_apply,root_cell q.odd,g]
  have hq := predictor_chord (bond_weak q v he live)
  have t := mismatch (z p.start) (z p.finish) (predict p (copied l (center l) V))
    (V b) (a.forward h' b)
  rw [add_mul,mul_assoc (meanCeiling _ _)]
  refine t.trans (add_le_add ?_ (hq.trans (mul_le_mul_of_nonneg_right
    (mean_le (v.templates _ _) _) (mul_nonneg (PatchGap.price_nn _) (width q.nn _)))))
  rw [r₀,r₁]
  exact weak_chord (weak_base q v he live)

include q v he live in
theorem noise_bound (c : Fin 3) :
    |(entries a d V).bond h' b c| ≤ PatchGap.projectionCost c *
      (2*((conversion + meanCeiling s (max F C)*price (max F C)) * (16*B*δ))) :=
  (coordinate_bound _ _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (output_chord q v he live) (by norm_num))
    (PatchGap.projection_nn c))

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.meanCeiling
#print axioms XuGap.AxialCopies.mean_le
#print axioms XuGap.AxialCopies.output_chord
#print axioms XuGap.AxialCopies.noise_bound
