import TreePaths.Split

/-! Condition on the selected links. The same measurable frame translates all the retained edges. Conditional normalization holds for every assignment of the selected links. -/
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

def depend (l : ℕ) [NeZero l] (t : edges σ l → SU2) :=
  frame σ (fill (edges σ l) t 1)

def rotateAt (l : ℕ) [NeZero l] (t : edges σ l → SU2)
    (v : retained (edges σ l) → SU2) (e : retained (edges σ l)) :=
  depend σ l t e.val.1 * v e * (depend σ l t (advance e.val.1 e.val.2))⁻¹

theorem selected (t : edges σ l → SU2) (v : retained (edges σ l) → SU2) :
    frame σ (fill (edges σ l) t v) = depend σ l t := by
  apply depends
  intro e he
  simp [fill,he]

theorem depend_measurable (l : ℕ) [NeZero l] : Measurable (depend σ l) :=
  (frame_measurable σ).comp ((fill_measurable (edges σ l)).comp
    (measurable_id.prodMk measurable_const))

theorem joint (l : ℕ) [NeZero l] : Measurable (Function.uncurry (rotateAt σ l)) := by
  have h : Measurable (fun p : (edges σ l → SU2) × (retained (edges σ l) → SU2) =>
      depend σ l p.1) := (depend_measurable σ l).comp measurable_fst
  apply measurable_pi_lambda
  intro e
  exact (((measurable_pi_apply e.val.1).comp h).mul
    ((measurable_pi_apply e).comp measurable_snd)).mul
      ((measurable_pi_apply (advance e.val.1 e.val.2)).comp h).inv

theorem conditional (t : edges σ l → SU2) :
    MeasurePreserving (rotateAt σ l t) (haar (retained (edges σ l))) (haar (retained (edges σ l))) :=
  rotate (fun e : retained (edges σ l) => depend σ l t e.val.1)
    (fun e => depend σ l t (advance e.val.1 e.val.2))

end
end XuGap.TreePaths
#print axioms XuGap.TreePaths.depend
#print axioms XuGap.TreePaths.rotateAt
#print axioms XuGap.TreePaths.selected
#print axioms XuGap.TreePaths.depend_measurable
#print axioms XuGap.TreePaths.joint
#print axioms XuGap.TreePaths.conditional
