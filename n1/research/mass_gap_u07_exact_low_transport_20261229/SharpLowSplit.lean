import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Tactic.Linarith

/-!
# The unobserved part of an orthogonal projection
-/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace XuGap.SharpLow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : E →ₗ[ℂ] E)

structure Orthogonal : Prop where
  twice : ∀ x, P (P x) = P x
  symm : P.IsSymmetric

def hidden : E →ₗ[ℂ] E := LinearMap.id - P

theorem hidden_apply (x : E) : hidden P x = x - P x := rfl

theorem split (x : E) : P x + hidden P x = x := by
  rw [hidden_apply,add_sub_cancel]

variable {P} (h : Orthogonal P)
include h

theorem Orthogonal.kill (x : E) : P (hidden P x) = 0 := by
  rw [hidden_apply,map_sub,h.twice,sub_self]

theorem Orthogonal.retain (x : E) : hidden P (P x) = 0 := by
  rw [hidden_apply,h.twice,sub_self]

theorem Orthogonal.rest : Orthogonal (hidden P) := by
  constructor
  · intro x
    rw [hidden_apply P (hidden P x),h.kill,sub_zero]
  · intro x y
    rw [hidden_apply,hidden_apply,inner_sub_left,inner_sub_right,h.symm x y]

theorem Orthogonal.norm_split (x : E) : ‖P x‖^2 + ‖hidden P x‖^2 = ‖x‖^2 := by
  have ho : ⟪P x, hidden P x⟫_ℂ = 0 := by rw [h.symm,h.kill,inner_zero_right]
  have hn := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  rw [split] at hn
  simpa only [sq] using hn.symm

theorem Orthogonal.bound (x : E) : ‖P x‖^2 ≤ ‖x‖^2 :=
  (le_add_of_nonneg_right (sq_nonneg ‖hidden P x‖)).trans_eq (h.norm_split x)

theorem Orthogonal.contract (x : E) : ‖P x‖ ≤ ‖x‖ :=
  le_of_sq_le_sq (h.bound x) (norm_nonneg _)

theorem Orthogonal.energy (x : E) : ⟪P x, x⟫_ℂ = (‖P x‖^2 : ℝ) := by
  have he := h.symm (P x) x
  rw [h.twice,inner_self_eq_norm_sq_to_K] at he
  simpa using he

#print axioms XuGap.SharpLow.Orthogonal
#print axioms XuGap.SharpLow.hidden
#print axioms XuGap.SharpLow.hidden_apply
#print axioms XuGap.SharpLow.split
#print axioms XuGap.SharpLow.Orthogonal.kill
#print axioms XuGap.SharpLow.Orthogonal.retain
#print axioms XuGap.SharpLow.Orthogonal.rest
#print axioms XuGap.SharpLow.Orthogonal.norm_split
#print axioms XuGap.SharpLow.Orthogonal.bound
#print axioms XuGap.SharpLow.Orthogonal.contract
#print axioms XuGap.SharpLow.Orthogonal.energy

end XuGap.SharpLow
