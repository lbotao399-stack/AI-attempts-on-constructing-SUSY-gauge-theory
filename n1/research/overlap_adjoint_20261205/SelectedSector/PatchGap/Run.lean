import PatchGap.Order
import SignedRows.RouteRadius

/-! Every generated axial read stays within the lift length in the original fine torus distance. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

open ActualNativeAxialWitnessGenerator851 ActualNativeGeneratedFlatGap851
  ActualNativeSignedRootedPredictor851
variable {B Kf Kc Kt : ℕ} {active : Finset (Coordinate n)} {e : Link n}
    {P : Finset (CurlRead n)} {Q : Cochain n → ℝ}

open ActualNativeFaceSelectorBall851 (nativeSupDist)
open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (distance_self distance_add distance_symm distance_reverse)

theorem one_step (x : Site n) (j : Fin 4) :
    nativeSupDist (anchor x) (anchor (advance x j)) ≤ 1 :=
  SignedRows.route_radius x [.inl j]

theorem radius_path (x : Site n) (p : List (Fin 4)) :
    nativeSupDist (anchor x) (anchor (pathEnd x p)) ≤ p.length := by
  induction p generalizing x with
  | nil => rw [pathEnd,List.length_nil,distance_self]
  | cons i p ih =>
    rw [pathEnd,List.length_cons,add_comm]
    exact (distance_add _ _ _).trans (Nat.add_le_add (one_step x i) (ih _))

theorem radius_face {x : Site n} {j : Fin 4} {t : List (Fin 4)} {p : CurlRead n}
    (h : p ∈ curlReads x j t) : nativeSupDist (anchor x) (anchor p.1) ≤ t.length := by
  induction t generalizing x with
  | nil => simp [curlReads] at h
  | cons i t ih =>
    rw [curlReads,List.mem_cons] at h
    rw [List.length_cons,add_comm]
    rcases h with rfl | h
    · exact (distance_self _).le.trans (Nat.zero_le _)
    exact (distance_add _ _ _).trans (Nat.add_le_add (one_step x i) (ih h))

theorem path_size (a : Fin 4 → ℕ) (h : ∀ i, a i ≤ B) :
    (fourAxis (a 0) (a 1) (a 2) (a 3)).length ≤ 4*B := by
  simp only [fourAxis,List.length_append,List.length_replicate]
  linarith [h 0,h 1,h 2,h 3]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.one_step
#print axioms XuGap.PatchGap.radius_path
#print axioms XuGap.PatchGap.radius_face
#print axioms XuGap.PatchGap.path_size
