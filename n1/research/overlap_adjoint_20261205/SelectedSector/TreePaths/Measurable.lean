import TreePaths.Haar

/-! Ordered noncommuting transport and root frames are measurable functions of the original link array. No continuity assumption on an observable is used. -/
namespace XuGap.TreePaths
noncomputable section
open scoped BigOperators

open ActualNativeSignedRootedPredictor851 ActualNativeCanonicalLiftPath851
open ActualNativeFaceSelectorBall851 (Index)
open List
variable {i j : Fin 4} {v w : Index} {a : List (Fin 4)} {p q : List Step}
open ActualFiniteSU2OverlapU01
open ActualNativeFaceSelectorBall851 (torusShift)
open ActualStoredFaceSelectorPrice851 (anchor)
open AxialCopies (source center cell root shift)
variable {l m : ℕ} [NeZero l] [NeZero m]
    {x y : Site (l*m)} {z : Site m} (σ : Site m → Equiv.Perm (Fin 4))
open ActualNativeLocalGapRow851 (pathReads stepRead)
variable {e : Link (l*m)} {s : Step}
open PatchGap (gauge)
open TreeSlice (travel)
variable (U : Config (l*m)) {V : Config (l*m)} (odd : l = 2*(l/2)+1)
open MeasureTheory
open scoped ENNReal

theorem path_measurable {n : ℕ} [NeZero n] (p : List Step) (x : Site n) :
    Measurable (fun A : Config n => travel A x p) := by
  induction p generalizing x with
  | nil => simp only [TreeSlice.empty]; exact measurable_const
  | cons s p ih =>
    simp only [TreeSlice.cons]
    apply Measurable.mul _ (ih (stepEnd x s))
    unfold AxialCopies.orient
    split
    · exact measurable_pi_apply _
    · exact (measurable_pi_apply _).inv

theorem frame_measurable : Measurable (fun A : Config (l*m) => frame σ A) :=
  measurable_pi_lambda _ fun _ => path_measurable _ _

theorem reduced_measurable : Measurable (fun A : Config (l*m) => reduced σ A) := by
  apply measurable_pi_lambda
  intro e
  exact (((measurable_pi_apply e.1).comp (frame_measurable σ)).mul (measurable_pi_apply e)).mul
    ((measurable_pi_apply (advance e.1 e.2)).comp (frame_measurable σ)).inv

end
end XuGap.TreePaths
#print axioms XuGap.TreePaths.path_measurable
#print axioms XuGap.TreePaths.frame_measurable
#print axioms XuGap.TreePaths.reduced_measurable
