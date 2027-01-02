import FrameComparison.Boundary

/-! A common assignment of coarse rotations cancels on the face. Apply the raw branch comparisons before adding the actual four noise chords. -/
namespace XuGap.FrameComparison
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ActualNativeCurvatureChord851 (chord)
open ActualFrameRowMinimizer851 ActualPredictorTrueMean851 ActualNativeQuaternionChord851
open ActualRepairPathCompatibility851 (chordInv chordConj)
open AxialCopies (distance relative left_iso right_iso distance_one)
open scoped InnerProductSpace
open ActualOldReverseRawTaggedPredictor432
open ActualNativeSignedPathStokes948 (signedTransport)
open ActualNativeSignedRootedPredictor851
variable {n m : ℕ} [NeZero n]
variable {Patch Order TagA TagB Box Edge Face : Type} {JN : ℕ}
variable (G : RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable [Fintype Patch] [Fintype Order]
variable (U : Config n) (a : Site m → TagA)
variable [NeZero m] [Fintype TagB] [Fintype Box] [Nonempty Box]
    (b : Link m → TagB) (hδ : G.δQ ≤ 1)

open ActualU1GaugeAdmissionU01 (plaquetteGroup)

def flat (c : Site m → SU2) : Config m := fun e => c e.1 * (c (advance e.1 e.2))⁻¹

theorem zero (c : Site m → SU2) (x : Site m) (i j : Fin 4) :
    chord (plaquetteGroup (flat c) x i j) = 0 := by
  rw [face]
  simp only [flat,mul_assoc,inv_mul_cancel_left,ActualMicroscopicRowsU01.advance_comm x i j]
  rw [← relative,mul_inv_cancel,AxialCopies.unit_chord]

theorem combine {k r : ℝ} (f g : Link m → ℝ) (h : ∀ e, k * f e ≤ r * g e)
    (x : Site m) (i j : Fin 4) : k * boundary f x i j ≤ r * boundary g x i j := by
  simp only [boundary,mul_add]
  exact add_le_add (add_le_add (h _) (h _)) (add_le_add (h _) (h _))

def connectorCost (c : Site m → SU2) (e : Link m) := mismatch G U a e (flat c e)

theorem predictor (c : Site m → SU2) (x : Site m) (i j : Fin 4) (hp : 0 ≤ G.δQ) :
    G.δQ * chord (plaquetteGroup (rawPredictor432 G U a b hδ) x i j) ≤
      2 * boundary (connectorCost G U a c) x i j := by
  have ha := two_paths (rawPredictor432 G U a b hδ) (flat c) x i j
  rw [zero,add_zero] at ha
  exact (mul_le_mul_of_nonneg_left ha hp).trans
    (combine _ _ (fun e => bond G U a b hδ e (flat c e)) x i j)

end
end XuGap.FrameComparison
#print axioms XuGap.FrameComparison.flat
#print axioms XuGap.FrameComparison.zero
#print axioms XuGap.FrameComparison.combine
#print axioms XuGap.FrameComparison.connectorCost
#print axioms XuGap.FrameComparison.predictor
