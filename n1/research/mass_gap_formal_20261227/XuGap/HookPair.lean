import XuGap.HookFrame

/-!
# One physical point multiplet supplies both orientations
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D}
    {V τ : Type*} [AddCommGroup V] [Module ℂ V]

variable (F : PointMultiplet S V τ)

theorem PointMultiplet.partial_pair (i j k l : Fin 2) (v : V) :
    F.deriv i j (F.deriv k l v) = F.deriv k l (F.deriv i j v) := by
  apply F.detects
  intro f t
  simp only [F.hd]
  exact S.deriv_pair _ _ _ _ _

def PointMultiplet.rightHook : HookFrame V where
  Q := F.Q
  bar := F.bar
  d := F.deriv
  J := F.J
  X := F.Xstar
  adj := F.adj_eq
  mixed := F.mixed
  square i j v := by
    apply F.detects
    intro f t
    simp only [map_add,F.hbar,Bool.not_not,map_zero]
    exact S.descent_dotted i j t _
  commute b i k v := by
    apply F.detects
    intro f t
    simp only [F.hQ,F.hd,S.undotted_deriv]
  partials := F.partial_pair

def PointMultiplet.leftHook : HookFrame V where
  Q := F.bar
  bar := F.Q
  d i j := F.deriv j i
  J i j := F.J j i
  X := F.X
  adj := F.anomaly_eq
  mixed b i v := (add_comm _ _).trans (F.mixed i b v)
  square i j v := F.fields.QQ i j v
  commute b i k v := by
    apply F.detects
    intro f t
    simp only [F.hbar,F.hd,S.dotted_deriv]
  partials i j k l := F.partial_pair j i l k

abbrev SpinStress (V : Type*) := SpinSlot → SpinSlot → V

def HookFrame.stress (R : HookFrame V) (T : SpinStress V) : Tensor3 V :=
  fun x y z => R.d x.1 x.2 (T y z)

def HookFrame.axial (R : HookFrame V) : Tensor3 V :=
  fun x y z => R.d x.1 x.2 (R.d y.1 y.2 (R.J z.1 z.2))

def PointMultiplet.rawTensor (T : SpinStress V) (κ : ℝ) (l : ℂ) : Tensor3 V :=
  hookRaw (F.rightHook.stress T) F.rightHook.axial (hookCoeff κ l) l

def PointMultiplet.tensor (T : SpinStress V) (κ : ℝ) (l : ℂ) : Tensor3 V :=
  hookProject (F.rawTensor T κ l)

theorem PointMultiplet.tensor_left (T : SpinStress V) (κ : ℝ) (l : ℂ) :
    hookFlip (F.tensor T κ l) =
      hookProject (hookRaw (F.leftHook.stress (fun x y => T x.swap y.swap))
        F.leftHook.axial (hookCoeff κ l) (-l)) := by
  rw [PointMultiplet.tensor,PointMultiplet.rawTensor,hookProject_flip,hookRaw_flip]
  rfl

#print axioms XuGap.PointMultiplet.partial_pair
#print axioms XuGap.PointMultiplet.tensor_left

end XuGap
