import LiteralTree.Physical

/-! Continuity of tree transport and of every lifted curvature cost in the original fine variables. -/
namespace XuGap.TreeTail
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
open ActualRepairReferenceMeasurable851
open AxialCopies (source center crosses copied bond)
open PhysicalComparison (energy bonds fluctuation perimeter term)
open PatchGap (Plaquette)
open scoped Classical
variable {l m : ℕ} [NeZero l] [NeZero m]
variable (τ : Site m → Equiv.Perm (Fin 4))
    (R P : ℕ) (C : ℝ) (U : Config (l*m)) (V : Config m)
    (B : Finset (Link m)) (S : Finset (Plaquette m))
local notation "X" => Config (l*m) × Config m

open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open TreeSlice (travel)

theorem transport {n : ℕ} [NeZero n] (x : Site n) (p : List Step) :
    Continuous (fun A : Config n => travel A x p) := by
  induction p generalizing x with
  | nil => simp only [TreeSlice.empty]; exact continuous_const
  | cons s p ih =>
    simp only [TreeSlice.cons]
    refine Continuous.mul ?_ (ih _)
    cases s <;> simp only [PatchGap.letter,AxialCopies.orient,Bool.false_eq_true,if_false,if_true]
    · exact continuous_apply _
    · exact (continuous_apply _).inv

theorem reduce (e : Link (l*m)) :
    Continuous (fun A : Config (l*m) => TreePaths.reduced τ A e) :=
  ((transport _ _).mul (continuous_apply e)).mul (transport _ _).inv

theorem face {n : ℕ} [NeZero n] (q : Plaquette n) :
    Continuous (fun A : Config n => TreeSlice.curvature A q) := by
  let h (i j) := (continuous_apply (A:=fun _ : Link n => SU2) (q.1,i)).mul
    (continuous_apply (advance q.1 i,j))
  exact chordContinuous.comp ((h q.2.val.1 q.2.val.2).mul (h q.2.val.2 q.2.val.1).inv)

theorem box {n : ℕ} [NeZero n] (x : Site n) :
    Continuous (fun A : Config n => AxialSupply.curvature R x A P) := by
  simp only [PhysicalComparison.read]
  exact continuous_finsetSum _ fun _ _ => face _

end
end XuGap.TreeTail
#print axioms XuGap.TreeTail.transport
#print axioms XuGap.TreeTail.reduce
#print axioms XuGap.TreeTail.face
#print axioms XuGap.TreeTail.box
