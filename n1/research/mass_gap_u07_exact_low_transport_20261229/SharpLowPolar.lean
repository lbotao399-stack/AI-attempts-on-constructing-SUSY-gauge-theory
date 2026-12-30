import XuGap.SharpLowSplit

/-!
# A partial isometry and its initial and final spaces
-/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace XuGap.SharpLow

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ Y] (N : E →ₗ[ℂ] Y)

def initial : E →ₗ[ℂ] E := (adjoint N).comp N

def Polar : Prop := ∀ x, N (adjoint N (N x)) = N x

theorem initial_apply (x : E) : initial N x = adjoint N (N x) := rfl

theorem initial_inner (x y : E) : ⟪initial N x, y⟫_ℂ = ⟪N x, N y⟫_ℂ :=
  adjoint_inner_left N y (N x)

variable {N} (h : Polar N)
include h

theorem Polar.dual : Polar (adjoint N) := by
  have he : N.comp ((adjoint N).comp N) = N := LinearMap.ext h
  have he' := congrArg (fun A : E →ₗ[ℂ] Y => adjoint A) he
  dsimp only at he'
  rw [adjoint_comp,adjoint_comp,adjoint_adjoint] at he'
  intro v
  rw [adjoint_adjoint]
  exact DFunLike.congr_fun he' v

theorem Polar.orthogonal : Orthogonal (initial N) := by
  constructor
  · intro x
    rw [initial_apply,initial_apply,h x]
  · intro x y
    rw [initial_inner,initial_apply,adjoint_inner_right]

theorem Polar.square (x : E) : ‖initial N x‖^2 = ‖N x‖^2 := by
  have he := initial_inner N x (initial N x)
  rw [show N (initial N x) = N x from h x] at he
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),he]

theorem Polar.identity (x : E) : ‖N x‖^2 + ‖hidden (initial N) x‖^2 = ‖x‖^2 := by
  rw [← h.square,h.orthogonal.norm_split]

theorem Polar.bound (x : E) : ‖N x‖^2 ≤ ‖x‖^2 :=
  (h.square x).symm.le.trans (h.orthogonal.bound x)

theorem Polar.kernel (x : E) : initial N x = 0 ↔ N x = 0 := by
  constructor
  · intro hz
    rw [← h x,← initial_apply,hz,map_zero]
  · intro hz
    rw [initial_apply,hz,map_zero]

#print axioms XuGap.SharpLow.initial
#print axioms XuGap.SharpLow.Polar
#print axioms XuGap.SharpLow.initial_apply
#print axioms XuGap.SharpLow.initial_inner
#print axioms XuGap.SharpLow.Polar.dual
#print axioms XuGap.SharpLow.Polar.orthogonal
#print axioms XuGap.SharpLow.Polar.square
#print axioms XuGap.SharpLow.Polar.identity
#print axioms XuGap.SharpLow.Polar.bound
#print axioms XuGap.SharpLow.Polar.kernel

end XuGap.SharpLow
