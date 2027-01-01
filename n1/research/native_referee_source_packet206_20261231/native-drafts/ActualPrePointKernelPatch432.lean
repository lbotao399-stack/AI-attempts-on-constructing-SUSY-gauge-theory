import ActualPrePointDirection432
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Patch the ACTUAL strict-time kernel of the selected smeared
word functional using the explicit Spin(4) frames from
ActualPrePointDirection. No PointLimit/RightAngles or other
full point smoothness is used. Overlap equality is the physical
compact tensor-bump uniqueness operand of the same W. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Matrix Complex Filter
open scoped Topology ContDiff
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

abbrev UnitDirection := {n : Space // n 0^2+n 1^2+n 2^2+n 3^2=1}

def directionSpin (n : UnitDirection) : SL2 :=
  ⟨(quaternion n.val)ᴴ,actualDirectionDet n.val n.2⟩

def strictTime {k : ℕ} (x : Fin k→Space) : Prop :=
  Function.Injective (fun i=>x i 3)

def directionChart {k : ℕ} (n : UnitDirection) : (Fin k→Space)→(Fin k→Space) :=
  fun x i=>directionMove n.val (x i)

/-- Literal direction chart is a smooth real-linear coordinate
map, before any actual correlators are defined. -/
def directionMoveLinear (n : Space) : Space→ₗ[ℝ] Space where
  toFun := directionMove n
  map_add' y z := by
    ext μ
    fin_cases μ <;> simp [directionMove] <;> ring
  map_smul' a y := by
    ext μ
    fin_cases μ <;> simp [directionMove] <;> ring

theorem directionChart_smooth {k : ℕ} (n : UnitDirection) :
    ContDiff ℝ ∞ (directionChart (k:=k) n) := by
  apply contDiff_pi.2
  intro i
  exact (directionMoveLinear n.val).toContinuousLinearMap.contDiff.comp
    (contDiff_apply ℝ Space i)

theorem strictTime_open (k : ℕ) :
    IsOpen {x : Fin k→Space | strictTime x} := by
  let D (ij : Fin k×Fin k) : Set (Fin k→Space) :=
    if ij.1=ij.2 then Set.univ else {x | x ij.1 3 ≠ x ij.2 3}
  have hD (ij : Fin k×Fin k) : IsOpen (D ij) := by
    classical
    by_cases h : ij.1=ij.2
    · simp [D,h]
    · rw [D,if_neg h]
      exact isOpen_ne (by fun_prop) (by fun_prop)
  have he : {x : Fin k→Space | strictTime x} = ⋂ ij, D ij := by
    classical
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_iInter]
    constructor
    · intro h ij
      by_cases e : ij.1=ij.2
      · simp [D,e]
      · exact (by simpa [D,e] using h.ne e)
    · intro h i j he
      by_contra hij
      exact (by simpa [D,hij] using h (i,j)) he
  rw [he]
  exact isOpen_iInter_of_finite hD

/-- Transport the actual strict-time point row by the full
smeared label action in the exact physical frame. -/
def actualLocalKernel (o : Ops V) (K : Points V) {k : ℕ}
    (n : UnitDirection) (x : Fin k→Space) :
    MultilinearMap ℂ (fun _ : Fin k=>V) ℂ :=
  (K k (directionChart n x)).compLinearMap
    (fun _=>o.rot (directionSpin n,1))

theorem actualChartExists {k : ℕ} (x : Fin k→Space) (hx : Function.Injective x) :
    ∃ n : UnitDirection,strictTime (directionChart n x) := by
  obtain ⟨n,hn,hi⟩ := actualUnitDistinctDirection k x hx
  exact ⟨⟨n,hn⟩,hi⟩

/-- The kernel is only defined by the actual local strict-time
row on distinct points. On the unused diagonal use zero,
preserving multilinearity. -/
def actualPatchedKernel (o : Ops V) (K : Points V) : Points V := by
  classical
  exact fun k x=>if hx : Function.Injective x then
    actualLocalKernel o K (Classical.choose (actualChartExists x hx)) x else 0

/-- Exact equality with EVERY admissible actual chart follows
from the known equality of their compact tensor bump readings.
No choice of time direction affects the produced point kernel. -/
theorem actualPatchedChartEq (o : Ops V) (K : Points V)
    (overlap : ∀ k (x : Fin k→Space) (n m : UnitDirection),
      strictTime (directionChart n x)→strictTime (directionChart m x)→
      actualLocalKernel o K n x=actualLocalKernel o K m x)
    {k : ℕ} (x : Fin k→Space) (n : UnitDirection)
    (hn : strictTime (directionChart n x)) :
    actualPatchedKernel o K k x=actualLocalKernel o K n x := by
  have hx : Function.Injective x := by
    intro i j hij
    exact hn (congrArg (fun y=>directionMove n.val y 3) hij)
  classical
  unfold actualPatchedKernel
  rw [dif_pos hx]
  exact overlap k x _ n (Classical.choose_spec (actualChartExists x hx)) hn

/-- The selected strict-time source and overlap uniqueness
construct the actual off-diagonal C∞ kernel, via explicit charts.
The kernel in the conclusion is not an assumed PointLimit. -/
theorem actualPatchedKernelSmooth (o : Ops V) (K : Points V)
    (strict : ∀ k v,ContDiffOn ℝ ∞ (fun x=>K k x v) {x | strictTime x})
    (overlap : ∀ k (x : Fin k→Space) (n m : UnitDirection),
      strictTime (directionChart n x)→strictTime (directionChart m x)→
      actualLocalKernel o K n x=actualLocalKernel o K m x) :
    ∀ k v,ContDiffOn ℝ ∞ (fun x=>actualPatchedKernel o K k x v)
      {x | Function.Injective x} := by
  intro k v x hx
  obtain ⟨n,hn⟩ := actualChartExists x hx
  have ho : IsOpen {z : Fin k→Space | strictTime (directionChart n z)} :=
    (strictTime_open k).preimage (directionChart_smooth n).continuous
  have hnear : ∀ᶠ z in 𝓝 x, strictTime (directionChart n z) :=
    ho.mem_nhds hn
  have hK : ContDiffAt ℝ ∞
      (fun z=>K k z (fun i=>o.rot (directionSpin n,1) (v i))) (directionChart n x) :=
    (strict k _).contDiffAt ((strictTime_open k).mem_nhds hn)
  have hloc : ContDiffAt ℝ ∞ (fun z=>actualLocalKernel o K n z v) x := by
    exact hK.comp x (directionChart_smooth n).contDiffAt
  apply ContDiffAt.contDiffWithinAt
  apply hloc.congr_of_eventuallyEq
  filter_upwards [hnear] with z hz
  exact congrArg (fun F : MultilinearMap ℂ (fun _ : Fin k=>V) ℂ=>F v)
    (actualPatchedChartEq o K overlap z n hz)

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualPatchedChartEq
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualPatchedKernelSmooth
