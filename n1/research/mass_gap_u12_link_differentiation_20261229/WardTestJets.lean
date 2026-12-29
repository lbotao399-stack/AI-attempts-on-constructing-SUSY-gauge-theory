import XuGap.WardLocalWords
import XuGap.WardCutoff

/-!
# Derivatives of the pre-overlap row and its actual right Dirac product
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured

variable {n : ℕ} [NeZero n] (R : LinkRotation n)

def TestPath (g : Config n → Test (Slot n)) : Prop :=
  ∀ U, WilsonOpen U → regularRow R.flow U g

def rowDot (g : Config n → Test (Slot n)) (U : Config n) : Test (Slot n) :=
  fun i => velocity R.flow (fun V => g V i) U

variable {R} {f g : Config n → Test (Slot n)}

theorem TestPath.fixed (R : LinkRotation n) (u : Test (Slot n)) :
    TestPath R (fun _ => u) := fun _ _ _ => along_const _

theorem TestPath.moving (h : TestPath R g) (U : Config n) (hu : WilsonOpen U) :
    Moving (fun t => g (R.flow.move t U)) (rowDot R g U) 0 :=
  Moving.coords fun i => (h U hu i).at_zero

theorem TestPath.sub (h : TestPath R f) (q : TestPath R g) :
    TestPath R (fun U => f U - g U) :=
  fun U hu i => (h U hu i).sub (q U hu i)

theorem TestPath.right (h : TestPath R g) {A : Config n → Op n}
    (ha : ∀ U, WilsonOpen U → Along R.flow A U) :
    TestPath R (fun U => g U ᵥ* A U) := by
  intro U hu i
  exact along_sum Finset.univ (fun j V => g V j * A V j i)
    (fun j => (h U hu j).times ((ha U hu).entry j i))

theorem TestPath.dirac (h : TestPath R g) :
    TestPath R (fun U => g U ᵥ* overlap U) :=
  h.right (fun U hu => along_dirac R U hu)

def erase_test (a : Bra (Slot n)) : Test (Slot n) →ₗ[ℂ] Bra (Slot n) where
  toFun := fun u => (physicalFrame n).A u a
  map_add' u v := by rw [(frame_linear n).A_add,LinearMap.add_apply]
  map_smul' c v := by rw [(frame_linear n).A_scale,LinearMap.smul_apply]; rfl

omit [NeZero n] in
theorem Moving.product {x y : ℝ → Bra (Slot n)} {dx dy : Bra (Slot n)}
    (hx : Moving x dx 0) (hy : Moving y dy 0) :
    Moving (fun t => x t * y t) (x 0 * dy + dx * y 0) 0 :=
  hy.act (A := fun t => LinearMap.mulLeft ℂ (x t))
    (dA := LinearMap.mulLeft ℂ dx) (fun a => hx.map (LinearMap.mulRight ℂ a))

#print axioms XuGap.Measured.TestPath
#print axioms XuGap.Measured.rowDot
#print axioms XuGap.Measured.TestPath.fixed
#print axioms XuGap.Measured.TestPath.moving
#print axioms XuGap.Measured.TestPath.sub
#print axioms XuGap.Measured.TestPath.right
#print axioms XuGap.Measured.TestPath.dirac
#print axioms XuGap.Measured.erase_test
#print axioms XuGap.Measured.Moving.product

end XuGap.Measured
