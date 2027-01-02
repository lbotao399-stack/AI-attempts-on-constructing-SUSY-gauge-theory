import FrameComparison.Flat

/-! The actual connector has exactly two endpoint errors and the comparison-frame displacement of its straight line. The same label is read at both endpoints. -/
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

theorem endpoints (A B c d g k u : SU2) :
    distance (A*u*B⁻¹) (c*d⁻¹) ≤
      (distance A (c*g) + distance (g*u) k) + distance B (d*k) := by
  have e : c*d⁻¹ = c*k*(d*k)⁻¹ := by group
  rw [e]
  refine (product _ _ _ _).trans (add_le_add ?_ (invert B (d*k)).le)
  have hi := AxialCopies.triangle (A*u) (c*g*u) (c*k)
  rw [right_iso,mul_assoc c g,left_iso] at hi
  exact hi

variable (c : Site m → SU2) (g : Site m → Patch → SU2)

def error (y : Site m) (i : Patch) :=
  distance (rawSelectedFrame432 G U a y i) (c y * g y i)

def straight (e : Link m) (t : TagB) :=
  distance (g e.1 (G.sampleLeft e t) *
    signedTransport U (G.site e.1 (G.sampleLeft e t)) (List.replicate G.L (.inl e.2)))
    (g (advance e.1 e.2) (G.sampleRight e t))

def average (e : Link m) (f : TagB → ℝ) := ∑ t, rawBondWeight432 G e t * f t

omit [Nonempty Box] in
theorem connector (e : Link m) : connectorCost G U a c e ≤
    (average G e (fun t => error G U a c g e.1 (G.sampleLeft e t)) +
     average G e (straight G U g e)) +
    average G e (fun t => error G U a c g (advance e.1 e.2) (G.sampleRight e t)) := by
  unfold connectorCost mismatch average
  simp only [← Finset.sum_add_distrib,← mul_add]
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (rawBondWeightNonneg432 G e t)
  exact endpoints _ _ _ _ _ _ _

end
end XuGap.FrameComparison
#print axioms XuGap.FrameComparison.endpoints
#print axioms XuGap.FrameComparison.error
#print axioms XuGap.FrameComparison.straight
#print axioms XuGap.FrameComparison.average
#print axioms XuGap.FrameComparison.connector
