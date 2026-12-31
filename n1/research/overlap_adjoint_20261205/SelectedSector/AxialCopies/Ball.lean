import AxialCopies.Operator
import AxialCopies.Box

/-! On the whole lifted fine or coarse ball, one and the same ordered gauge controls all positive links. Only plaquette bases in the ninefold ball are tested. -/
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

open scoped Matrix.Norms.Operator

variable {δ : ℝ}

theorem ball_gauge (U : Config n) (hn : 2*R+1 < n) (hd : 0 ≤ δ)
    (test : ∀ y : Site n, nativeSupDist (anchor x) (anchor y) ≤ 9*R →
      ∀ i j : Fin 4, chord (face U y i j) ≤ δ)
    {e : Link n} (he : nativeSupDist (anchor x) (anchor e.1) ≤ R) :
    let g := axial U (lowerCorner x R)
    ‖fundamental (PatchGap.gauge g U e)-1‖ ≤ 16*(R:ℝ)*δ := by
  have l := ball_lift hn (x := x) (A := {e}) (by simpa only [Finset.mem_singleton,
    forall_eq] using he)
  have h := operator_axial U (by omega) l hd (fun f hf => test f.1
    (((distance_add _ _ _).trans (Nat.add_le_add (lower_distance _ _)
      (PatchGap.lift_face l hf))).trans (by omega)) f.2.1 f.2.2) e (Finset.mem_singleton_self e)
  exact h.trans_eq (by push_cast; ring)

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.ball_gauge
