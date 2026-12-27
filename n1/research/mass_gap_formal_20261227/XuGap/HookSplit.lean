import XuGap.HookProjection

/-!
# The two polarizations retain exactly the traceless hook
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y]

set_option maxHeartbeats 2800000 in
theorem hookProject_part (D : Tensor3 Y) (b : Fin 2) :
    hookPart (hookProject D) b = symThree (hookPart D b) := by
  funext i j k
  fin_cases b <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [hookPart,hookProject,spinMetric,spinTrace,spinEps,hookSkew,symThree] <;> module

theorem hookRead_project (D : Tensor3 Y) (b : Fin 2) (z : WeylPair) :
    hookRead (hookProject D) b z = hookRead D b z := by
  rw [hookRead,hookProject_part,spinCube_sym]
  rfl

set_option maxHeartbeats 1000000 in
theorem hookSkew_split (D : Tensor3 Y) (x y z : SpinSlot) :
    hookSkew D x y z = (1/2:ℂ) •
      (spinEps x.1 y.1 • hookPart (hookSkew D) z.1 x.2 y.2 z.2 +
       spinEps x.2 y.2 • hookPart (hookFlip (hookSkew D)) z.2 x.1 y.1 z.1) := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  obtain ⟨m,n⟩ := z
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [hookPart,hookSkew,spinEps,hookFlip] <;> module

theorem hookProject_split (D : Tensor3 Y) (x y z : SpinSlot) :
    hookProject D x y z = (1/2:ℂ) •
      (spinEps x.1 y.1 • symThree (hookPart D z.1) x.2 y.2 z.2 +
       spinEps x.2 y.2 • symThree (hookPart (hookFlip D) z.2) x.1 y.1 z.1) := by
  have h : hookSkew (hookProject D) = hookProject D := by
    funext i j k
    exact hookProject_skew D i j k
  simpa only [h,hookProject_flip,hookProject_part] using hookSkew_split (hookProject D) x y z

theorem hookProject_zero (D : Tensor3 Y) (a : ∀ b z, hookRead D b z = 0)
    (b : ∀ i z, hookRead (hookFlip D) i z = 0) : hookProject D = 0 := by
  funext x y z
  rw [hookProject_split,symThree_zero _ (a _),symThree_zero _ (b _)]
  simp

theorem hookProject_twice (D : Tensor3 Y) :
    hookProject (hookProject D) = hookProject D := by
  have h (M : ThreeSpin Y) : symThree (symThree M) = symThree M := by
    funext i j k
    simp only [symThree]
    module
  funext x y z
  simp only [hookProject_split,hookProject_part,hookProject_flip,h]

#print axioms XuGap.hookProject_part
#print axioms XuGap.hookRead_project
#print axioms XuGap.hookSkew_split
#print axioms XuGap.hookProject_split
#print axioms XuGap.hookProject_zero
#print axioms XuGap.hookProject_twice

end XuGap
