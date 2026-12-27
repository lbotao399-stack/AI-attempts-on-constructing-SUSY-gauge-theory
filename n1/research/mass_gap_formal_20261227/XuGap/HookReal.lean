import XuGap.HookInverse
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Real projection in signature (+ − − −)

The six independent antisymmetric pairs are (01,02,03) and (23,31,12).
Each row retains a full covariant last slot. In this order the Lorentz
star with ε₀₁₂₃ = +1 sends (E,B) to (B,−E). The four traces and four
alternations below characterize exactly the hook.
-/
noncomputable section
namespace XuGap

structure HookSix (X : Type*) where
  e : HookPanel X
  b : HookPanel X

variable {X Y : Type*}

def HookSix.map (f : X → Y) (A : HookSix X) : HookSix Y :=
  ⟨A.e.map f,A.b.map f⟩

def HookSix.zero [Zero X] : HookSix X := ⟨HookPanel.zero,HookPanel.zero⟩

def HookPanel.row1 (A : HookPanel X) := ![A.t1,A.x1,A.y1,A.z1]
def HookPanel.row2 (A : HookPanel X) := ![A.t2,A.x2,A.y2,A.z2]
def HookPanel.row3 (A : HookPanel X) := ![A.t3,A.x3,A.y3,A.z3]

variable [AddCommGroup X] [Module ℂ X] (A : HookSix X)

def HookSix.tensor (i j k : Fin 4) : X :=
  ![![0,A.e.row1 k,A.e.row2 k,A.e.row3 k],
    ![-A.e.row1 k,0,A.b.row3 k,-A.b.row2 k],
    ![-A.e.row2 k,-A.b.row3 k,0,A.b.row1 k],
    ![-A.e.row3 k,A.b.row2 k,-A.b.row1 k,0]] i j

omit [Module ℂ X] in
theorem HookSix.skew (i j k : Fin 4) : A.tensor i j k = -A.tensor j i k := by
  fin_cases i <;> fin_cases j <;> simp [tensor]

def HookSix.hook : Prop :=
  A.e.t1-A.b.z2+A.b.y3 = 0 ∧ A.e.t2-A.b.x3+A.b.z1 = 0 ∧
  A.e.t3-A.b.y1+A.b.x2 = 0 ∧ A.e.x1+A.e.y2+A.e.z3 = 0 ∧
  A.b.t1+A.e.z2-A.e.y3 = 0 ∧ A.b.t2+A.e.x3-A.e.z1 = 0 ∧
  A.b.t3+A.e.y1-A.e.x2 = 0 ∧ A.b.x1+A.b.y2+A.b.z3 = 0

def HookSix.project : HookSix X :=
  let u := (1/3:ℂ) • (A.e.t1-A.b.z2+A.b.y3)
  let v := (1/3:ℂ) • (A.e.t2-A.b.x3+A.b.z1)
  let w := (1/3:ℂ) • (A.e.t3-A.b.y1+A.b.x2)
  let r := (1/3:ℂ) • (A.e.x1+A.e.y2+A.e.z3)
  let d := (1/3:ℂ) • (A.b.t1+A.e.z2-A.e.y3)
  let f := (1/3:ℂ) • (A.b.t2+A.e.x3-A.e.z1)
  let g := (1/3:ℂ) • (A.b.t3+A.e.y1-A.e.x2)
  let h := (1/3:ℂ) • (A.b.x1+A.b.y2+A.b.z3)
  ⟨⟨A.e.t1-u,A.e.x1-r,A.e.y1-g,A.e.z1+f,A.e.t2-v,A.e.x2+g,A.e.y2-r,A.e.z2-d,
      A.e.t3-w,A.e.x3-f,A.e.y3+d,A.e.z3-r⟩,
    ⟨A.b.t1-d,A.b.x1-h,A.b.y1+w,A.b.z1-v,A.b.t2-f,A.b.x2-w,A.b.y2-h,A.b.z2+u,
      A.b.t3-g,A.b.x3+v,A.b.y3-u,A.b.z3-h⟩⟩

theorem HookSix.project_hook : A.project.hook := by
  simp only [hook,project]
  exact ⟨by module,by module,by module,by module,by module,by module,by module,by module⟩

theorem HookSix.fixed (h : A.hook) : A.project = A := by
  obtain ⟨hu,hv,hw,hr,hd,hf,hg,hh⟩ := h
  simp [project,hu,hv,hw,hr,hd,hf,hg,hh]

theorem HookSix.real (f : X →ₗ⋆[ℂ] X) : (A.map f).project = A.project.map f := by
  simp [map,HookPanel.map,project,map_smulₛₗ,map_ofNat]

/-- ζ is +i or −i. Absorb the two axis phases into the entries. -/
def HookSix.chiral (ζ : ℂ) : HookPanel X :=
  ⟨A.e.t1-ζ • A.b.t1,A.e.x1-ζ • A.b.x1,ζ • A.e.y1+A.b.y1,A.e.z1-ζ • A.b.z1,
    ζ • A.e.t2+A.b.t2,ζ • A.e.x2+A.b.x2,-A.e.y2+ζ • A.b.y2,ζ • A.e.z2+A.b.z2,
    A.e.t3-ζ • A.b.t3,A.e.x3-ζ • A.b.x3,ζ • A.e.y3+A.b.y3,A.e.z3-ζ • A.b.z3⟩

set_option maxHeartbeats 2400000 in
theorem HookSix.chiral_project (ζ : ℂ) :
    A.project.chiral ζ = (A.chiral ζ).cut := by
  simp only [chiral,project,HookPanel.cut]
  congr 1 <;> module

theorem HookSix.chiral_map [AddCommGroup Y] [Module ℂ Y] (f : X →ₗ[ℂ] Y) (ζ : ℂ) :
    (A.map f).chiral ζ = (A.chiral ζ).map f := by
  simp [map,chiral,HookPanel.map]

theorem HookSix.tensor_map [AddCommGroup Y] [Module ℂ Y] (f : X →ₗ[ℂ] Y)
    (i j k : Fin 4) : (A.map f).tensor i j k = f (A.tensor i j k) := by
  have h (P : HookPanel X) :
      (P.map f).row1 k = f (P.row1 k) ∧ (P.map f).row2 k = f (P.row2 k) ∧
        (P.map f).row3 k = f (P.row3 k) := by
    fin_cases k <;> simp [HookPanel.map,HookPanel.row1,HookPanel.row2,HookPanel.row3]
  fin_cases i <;> fin_cases j <;>
    simp [tensor,map,(h A.e).1,(h A.e).2.1,(h A.e).2.2,(h A.b).1,(h A.b).2.1,(h A.b).2.2]

#print axioms XuGap.HookSix.skew
#print axioms XuGap.HookSix.project_hook
#print axioms XuGap.HookSix.fixed
#print axioms XuGap.HookSix.real
#print axioms XuGap.HookSix.chiral_project
#print axioms XuGap.HookSix.chiral_map
#print axioms XuGap.HookSix.tensor_map
end XuGap
