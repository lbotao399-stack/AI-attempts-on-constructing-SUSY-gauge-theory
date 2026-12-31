import ChargeLimit.ChannelWedge

/-! The derivative-free solution space and the chirality of every current. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

variable {X : Bare}

def lowSpace (c : Bool) := Submodule.span ℂ ({wedge c} : Set Bare)

theorem low_iff : X ∈ lowSpace c ↔ Lowest c X := by
  rw [lowSpace,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨z,rfl⟩
    have h := wedge_lowest c
    constructor
    · intro r s
      simp only [Pi.smul_apply,h.skew r s,smul_neg]
    · intro r s
      simp only [Pi.smul_apply,Matrix.mul_smul,h.chiral]
    intro i j hij r s
    simp only [Pi.smul_apply,Matrix.mul_smul,Matrix.smul_mul,h.move i j hij]
    exact smul_comm _ _ _
  exact fun h => ⟨_,h.classify.symm⟩

theorem low_dim (c : Bool) : Module.finrank ℂ (lowSpace c) = 1 :=
  finrank_span_singleton (wedge_ne c)

lemma tri_opposite (c : Bool) (μ r s : Fin 4) :
    proj c * tri μ r s = tri μ r s * proj (!c) := by
  rw [tri,← Matrix.mul_assoc,proj_even,Matrix.mul_assoc,proj_slide]
  simp only [Matrix.mul_assoc]

lemma S_opposite (c : Bool) (μ r s : Fin 4) :
    S c μ r s * proj (!c) = S c μ r s := by
  by_cases h : r = s
  · subst s; rw [(S_current c).zero,Matrix.zero_mul]
  rw [S,if_neg h,tri_opposite,Matrix.mul_assoc,proj_square]

theorem opposite (h : Current c A) (μ r s : Fin 4) :
    A μ r s * proj (!c) = A μ r s := by
  rw [← h.classify,combo_apply,T]
  split <;> simp only [Matrix.add_mul,Matrix.smul_mul,Matrix.neg_mul,S_opposite]

end ChargeLimit.Channel
