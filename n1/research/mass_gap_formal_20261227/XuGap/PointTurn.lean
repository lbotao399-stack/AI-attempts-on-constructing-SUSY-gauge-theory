import XuGap.VectorCovariance
import XuGap.SpinFrame
import XuGap.TurnSite

/-!
# A tensor law at the origin, then on every positive band
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}


variable {C} {v w : V} {g : Λ} {z : ℂ} {u t : WeylPair} {j : ℝ}

theorem MultipletChart.point_entry (C : MultipletChart Z F) (v : V) :
    SliceEntry J e (C.scaledPoint e v) (C.point v) := by
  intro b _ a d
  have h (p : Bool) : C.part p (b*e) v =
      physicalPoint (Z.fields.form (C.label p v)) (b*e) 0 := rfl
  rw [scaledPoint,C.split,h,h,ContinuousLinearMap.add_apply,inner_add_right,
    physicalPoint_element,physicalPoint_element]
  rfl

def PointTurn (C : MultipletChart Z F) (g : Λ) (z : ℂ) (v w : V) : Prop :=
  ∀ a d, C.point w (Z.action.transform g a) (Z.action.transform g d) = z*C.point v a d

theorem PointTurn.slice (h : PointTurn C g z v w) :
    SliceTurn Z.action g e z (C.scaledPoint e v) (C.scaledPoint e w) := by
  intro b c i j hb hc hi hj wi wj
  have ht (x : H) (hx : FiniteLeg J e b x) (wx : FiniteLeg J e c ((Z.action.motion g).W x)) :
      (J.input (c*e)).includeBand ((Z.action.motion g).W x) =
        Z.action.transform g ((J.input (b*e)).includeBand x) := by
    apply Subtype.ext
    change J.cut (c*e) _ = (Z.action.motion g).W (J.cut (b*e) x)
    rw [show J.cut (b*e) x = x from hx]
    exact wx
  rw [C.point_entry e w c hc,C.point_entry e v b hb,ht i hi wi,ht j hj wj,h]

def SpinFrame.component (T : SpinFrame Z u t) (C : MultipletChart Z F)
    (j : ℝ) (v w : V) :=
  ∀ E : GapScale, PointTurn C (T.boost E).g (boostFactor E j) v w

def SpinFrame.separation (T : SpinFrame Z u t) (x y : Spatial) :=
  ∀ E : GapScale, Z.action.position (T.boost E).g (spaceVector x) = spaceVector y

#print axioms XuGap.MultipletChart.point_entry
#print axioms XuGap.PointTurn.slice

end XuGap
