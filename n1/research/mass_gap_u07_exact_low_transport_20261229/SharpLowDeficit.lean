import XuGap.SharpLowWindow
import XuGap.SharpLowGram

/-!
# From the norm deficit of the physical observer to the angle

No reciprocal smallest positive singular value enters this argument.
-/

noncomputable section
open LinearMap XuGap.Sprint07
namespace XuGap.SharpLow

variable {E Y ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [FiniteDimensional ℂ Y] [Fintype ι]
    (b : OrthonormalBasis ι ℂ E) (e : ι → ℝ) (q c : ℝ)
    (B : E →ₗ[ℂ] Y) (σ : ℝ)

def retainedSpace := initial (normalized B)

theorem retained_orthogonal : Orthogonal (retainedSpace B) :=
  (normalized_polar B).orthogonal

theorem retained_null (x : E) : retainedSpace B x = 0 ↔ B x = 0 :=
  original_kernel B x

theorem norm_deficit (hu : ∀ x, ‖B x‖^2 ≤ σ^2 * ‖x‖^2) (x : E) :
    σ^2 * ‖hidden (retainedSpace B) x‖^2 ≤ σ^2 * ‖x‖^2 - ‖B x‖^2 := by
  have h := hu (retainedSpace B x)
  rw [retainedSpace,original_fix] at h
  have h1 := congrArg (fun r => σ^2 * r) ((retained_orthogonal B).norm_split x)
  dsimp only at h1
  rw [mul_add] at h1
  exact le_sub_iff_add_le.mpr ((add_le_add le_rfl h).trans_eq ((add_comm _ _).trans h1))

theorem angle_of_deficit (hs : 0 < σ) (hu : ∀ x, ‖B x‖^2 ≤ σ^2 * ‖x‖^2)
    (hl : ∀ x, Low b e q x → σ^2 * ‖x‖^2 - ‖B x‖^2 ≤ σ^2 * (c^2 * ‖x‖^2)) :
    Angle b e q c (retainedSpace B) := by
  intro x hx
  exact le_of_mul_le_mul_left ((norm_deficit B σ hu x).trans (hl x hx)) (sq_pos_of_pos hs)

#print axioms XuGap.SharpLow.retainedSpace
#print axioms XuGap.SharpLow.retained_orthogonal
#print axioms XuGap.SharpLow.retained_null
#print axioms XuGap.SharpLow.norm_deficit
#print axioms XuGap.SharpLow.angle_of_deficit

end XuGap.SharpLow
