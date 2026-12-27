import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# One chiral half of the real hook

Use the electric and magnetic rows of the first two slots. In the
half E − iB multiply row 2 and column 2 by i. In E + iB multiply both
by −i. This makes the eight interpolation rows rational in either
half. The time column is denoted t. The trace and three alternating
relations become disjoint three-term relations.
-/
noncomputable section
namespace XuGap

structure HookPanel (X : Type*) where
  t1 : X
  x1 : X
  y1 : X
  z1 : X
  t2 : X
  x2 : X
  y2 : X
  z2 : X
  t3 : X
  x3 : X
  y3 : X
  z3 : X

variable {X Y : Type*}

def HookPanel.map (f : X → Y) (H : HookPanel X) : HookPanel Y :=
  ⟨f H.t1,f H.x1,f H.y1,f H.z1,f H.t2,f H.x2,f H.y2,f H.z2,f H.t3,f H.x3,f H.y3,f H.z3⟩

def HookPanel.zero [Zero X] : HookPanel X := ⟨0,0,0,0,0,0,0,0,0,0,0,0⟩

variable [AddCommGroup X] [Module ℂ X] (H : HookPanel X)

def HookPanel.hook : Prop :=
  H.t1 - H.z2 + H.y3 = 0 ∧ H.t2 - H.z1 + H.x3 = 0 ∧
  H.t3 - H.y1 + H.x2 = 0 ∧ H.x1 - H.y2 + H.z3 = 0

def HookPanel.cut : HookPanel X :=
  let u := (1/3:ℂ) • (H.t1-H.z2+H.y3)
  let v := (1/3:ℂ) • (H.t2-H.z1+H.x3)
  let w := (1/3:ℂ) • (H.t3-H.y1+H.x2)
  let r := (1/3:ℂ) • (H.x1-H.y2+H.z3)
  ⟨H.t1-u,H.x1-r,H.y1+w,H.z1+v,H.t2-v,H.x2-w,H.y2+r,H.z2+u,
    H.t3-w,H.x3-v,H.y3-u,H.z3-r⟩

theorem HookPanel.cut_hook : H.cut.hook := by
  simp only [cut,hook]
  exact ⟨by module,by module,by module,by module⟩

theorem HookPanel.fixed (h : H.hook) : H.cut = H := by
  obtain ⟨hu,hv,hw,hr⟩ := h
  simp [cut,hu,hv,hw,hr]

/-- The contraction is half of ε_ac D_(az,cz,bz). The scaled Pauli
rows of the last index are (a,b,−b,a) and (b,a,a,−b). -/
def HookPanel.sample (a b t x y z : ℂ) : X :=
  (a^2-b^2) • (t • H.t1+x • H.x1+y • H.y1+z • H.z1) +
  (a^2+b^2) • (t • H.t2+x • H.x2+y • H.y2+z • H.z2) -
  (2*a*b) • (t • H.t3+x • H.x3+y • H.y3+z • H.z3)

def HookPanel.left (a b : ℂ) := H.sample a b a b (-b) a
def HookPanel.right (a b : ℂ) := H.sample a b b a a (-b)

set_option maxHeartbeats 800000 in
theorem HookPanel.sample_cut (a b : ℂ) :
    H.cut.left a b = H.left a b ∧ H.cut.right a b = H.right a b := by
  constructor <;> simp only [left,right,sample,cut] <;> module

theorem HookPanel.natural [AddCommGroup Y] [Module ℂ Y] (f : X →ₗ[ℂ] Y) :
    (H.map f).cut = H.cut.map f ∧
    ∀ a b, (H.map f).left a b = f (H.left a b) ∧
      (H.map f).right a b = f (H.right a b) := by
  simp [cut,map,left,right,sample,map_sub,map_add,map_smul]

#print axioms XuGap.HookPanel.cut_hook
#print axioms XuGap.HookPanel.fixed
#print axioms XuGap.HookPanel.sample_cut
#print axioms XuGap.HookPanel.natural
end XuGap
