import XuGap.HookCubic

/-!
# Antisymmetry, subtraction of the three-form and subtraction of the metric trace
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y]

def spinEps (i j : Fin 2) : ℂ :=
  if i = j then 0 else if i = 0 then 1 else -1

theorem spinEps_swap (i j : Fin 2) : spinEps i j = -spinEps j i := by
  fin_cases i <;> fin_cases j <;> simp [spinEps]

/-- The common scalar multiplying the metric cancels in trace insertion. -/
def spinMetric (x y : SpinSlot) := spinEps x.1 y.1 * spinEps x.2 y.2

def spinTrace (D : Tensor3 Y) (y : SpinSlot) :=
  D (0,0) y (1,1) - D (0,1) y (1,0) - D (1,0) y (0,1) + D (1,1) y (0,0)

def hookFlip (D : Tensor3 Y) : Tensor3 Y := fun x y z => D x.swap y.swap z.swap

def hookSkew (D : Tensor3 Y) : Tensor3 Y :=
  fun x y z => (1/2:ℂ) • (D x y z - D y x z)

def hookProject (D : Tensor3 Y) : Tensor3 Y := fun x y z =>
  let A := hookSkew D
  A x y z - (1/3:ℂ) • (A x y z + A y z x + A z x y) -
    (1/3:ℂ) • (spinMetric x z • spinTrace A y - spinMetric y z • spinTrace A x)

def hookPart (D : Tensor3 Y) (b : Fin 2) : ThreeSpin Y :=
  fun i j k => D (0,i) (1,j) (b,k) - D (1,i) (0,j) (b,k)

def hookRead (D : Tensor3 Y) (b : Fin 2) (z : WeylPair) := spinCube (hookPart D b) z

omit [AddCommGroup Y] [Module ℂ Y] in
theorem hookFlip_flip (D : Tensor3 Y) : hookFlip (hookFlip D) = D := rfl

theorem hookProject_flip (D : Tensor3 Y) :
    hookFlip (hookProject D) = hookProject (hookFlip D) := by
  funext x y z
  simp only [hookFlip,hookProject,spinTrace,spinMetric,hookSkew,Prod.swap_prod_mk,
    Prod.fst_swap,Prod.snd_swap]
  module

theorem hookProject_skew (D : Tensor3 Y) (x y z : SpinSlot) :
    hookSkew (hookProject D) x y z = hookProject D x y z := by
  simp only [hookSkew,hookProject]
  module

theorem hookProject_id (D : Tensor3 Y)
    (a : ∀ x y z, D x y z = -D y x z)
    (b : ∀ x y z, D x y z + D y z x + D z x y = 0)
    (c : ∀ y, spinTrace D y = 0) : hookProject D = D := by
  have h : hookSkew D = D := by
    funext x y z
    unfold hookSkew
    rw [a y x z]
    module
  funext x y z
  simp [hookProject,h,b,c]

#print axioms XuGap.spinEps_swap
#print axioms XuGap.hookFlip_flip
#print axioms XuGap.hookProject_flip
#print axioms XuGap.hookProject_skew
#print axioms XuGap.hookProject_id

end XuGap
