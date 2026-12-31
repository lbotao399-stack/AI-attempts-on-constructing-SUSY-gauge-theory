import ChargeLimit.CubeCurrents

/-! The solution space of the six homogeneous intertwining systems
at either chirality is a complex submodule. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}

def space (c : Bool) : Submodule ℂ Kernel where
  carrier := {A | Current c A}
  zero_mem' := by
    constructor
    · intro μ r s; simp
    · intro μ r s; simp
    intro i j _ μ r s
    simp
  add_mem' := by
    intro A B h k
    change Current c A at h
    change Current c B at k
    constructor
    · intro μ r s
      simp only [Pi.add_apply,h.skew μ r s,k.skew μ r s,neg_add]
    · intro μ r s
      simp only [Pi.add_apply,Matrix.mul_add,h.chiral,k.chiral]
    intro i j hij μ r s
    simp only [Pi.add_apply,Matrix.mul_add,Matrix.add_mul,h.move i j hij μ r s,
      k.move i j hij μ r s,smul_add]
  smul_mem' := by
    intro z A h
    change Current c A at h
    constructor
    · intro μ r s
      simp only [Pi.smul_apply,h.skew μ r s,smul_neg]
    · intro μ r s
      simp only [Pi.smul_apply,Matrix.mul_smul,h.chiral]
    intro i j hij μ r s
    simp only [Pi.smul_apply,Matrix.mul_smul,Matrix.smul_mul,h.move i j hij μ r s]
    exact smul_comm _ _ _

def combo (c : Bool) (z y : ℂ) : Kernel := z • S c + y • T c

lemma combo_apply (c : Bool) (z y : ℂ) (μ r s : Fin 4) :
    combo c z y μ r s = z • S c μ r s + y • T c μ r s := rfl

lemma combo_current (c : Bool) (z y : ℂ) : Current c (combo c z y) :=
  (space c).add_mem ((space c).smul_mem z (S_current c)) ((space c).smul_mem y (T_current c))

lemma combo_off (c : Bool) (z y : ℂ) (μ : Fin 4) (hrs : r ≠ s) :
    combo c z y μ r s =
      (if μ = r ∨ μ = s then z-y else z+y) • (proj c * tri μ r s) := by
  rw [combo_apply,T,S,if_neg hrs]
  split
  · rw [smul_neg,sub_smul,sub_eq_add_neg]
  rw [add_smul]

end ChargeLimit.Cube
