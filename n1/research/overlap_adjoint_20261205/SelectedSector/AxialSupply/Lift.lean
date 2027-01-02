import AxialSupply.Grid

/-! Each positive step adds the genuine lifted unit vector, and its periodic endpoint is the native successor of the original site. -/
namespace XuGap.AxialSupply
noncomputable section
open scoped BigOperators

open Function (update)
variable {p : ℕ}
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851
open ActualNativeSignedPathStokes948 (signedTransport stepUnit)
open ActualNativePathEdit948 (signedTransport_append)
open ActualNativeCurvatureChord851 (chord)
open ActualU1GaugeAdmissionU01 (plaquetteGroup)
open Step17Source.Occupied.Marked (actualOldRawPatchUnit432 ActualOldRawPatchEdge432 ActualOldRawPatchFace432)
variable {n : ℕ} [NeZero n] (R : ℕ) (b : Site n) (U : Config n)

def lift (x : Box p) : LiftVector := fun k => ((x k).val : ℤ) - R

def site (x : Box p) := endSigned b (canonicalRoute (lift R x))

theorem injective : Function.Injective (lift R (p:=p)) := by
  intro x y e
  funext i
  apply Fin.ext
  have a := congrFun e i
  unfold lift at a
  omega

theorem lifted {x : Box p} {i : Fin 4} (h : room x i) :
    lift R (up x i) = lift R x + actualOldRawPatchUnit432 i := by
  funext j
  by_cases e : j = i
  · subst j
    simp only [lift,Pi.add_apply,rise h,actualOldRawPatchUnit432,if_true]
    omega
  simp [lift,stay x e,actualOldRawPatchUnit432,e]

theorem reaches {x : Box p} {i : Fin 4} (h : room x i) :
    site R b (up x i) = advance (site R b x) i := by
  rw [site,lifted R h,LiteralPatch.edge]
  rfl

theorem available {x y : Box p} {i : Fin 4}
    (h : lift R y = lift R x + actualOldRawPatchUnit432 i) : room x i := by
  have a := congrFun h i
  simp only [lift,Pi.add_apply,actualOldRawPatchUnit432,if_true] at a
  unfold room
  omega

end
end XuGap.AxialSupply
#print axioms XuGap.AxialSupply.lift
#print axioms XuGap.AxialSupply.site
#print axioms XuGap.AxialSupply.injective
#print axioms XuGap.AxialSupply.lifted
#print axioms XuGap.AxialSupply.reaches
#print axioms XuGap.AxialSupply.available
