import XuGap.SharpLowRawIterate

/-!
# Transport through the finite update

An additive norm-preserving change of the fine and output frames
suffices. This includes charge conjugation as well as complex linear
gauge changes.
-/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace XuGap.SharpLow

variable {E E' Y Y' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup Y'] [InnerProductSpace ℂ Y']
    (S : E ≃+ E') (hs : ∀ x, ‖S x‖ = ‖x‖)
    (T : Y ≃+ Y') (ht : ∀ x, ‖T x‖ = ‖x‖)

include hs in
theorem inner_part (x y : E) :
    RCLike.re ⟪S x,S y⟫_ℂ = RCLike.re ⟪x,y⟫_ℂ := by
  have h := norm_add_sq (𝕜 := ℂ) (S x) (S y)
  rw [← map_add,hs,hs,hs] at h
  linarith only [h,norm_add_sq (𝕜 := ℂ) x y]

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ E']
    [FiniteDimensional ℂ Y] [FiniteDimensional ℂ Y']
    {A : E →ₗ[ℂ] Y} {B : E' →ₗ[ℂ] Y'}
    (ha : ∀ x, T (A x) = B (S x))

include hs ht ha

theorem dual_transport (y : Y) :
    S (adjoint A y) = adjoint B (T y) := by
  have h (x : E') : RCLike.re ⟪x,S (adjoint A y)⟫_ℂ =
      RCLike.re ⟪x,adjoint B (T y)⟫_ℂ := by
    obtain ⟨v,rfl⟩ := S.surjective x
    rw [inner_part S hs,adjoint_inner_right,adjoint_inner_right,← ha,inner_part T ht]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  let d := S (adjoint A y) - adjoint B (T y)
  have e := h d
  have hd : RCLike.re ⟪d,S (adjoint A y) - adjoint B (T y)⟫_ℂ = 0 := by
    rw [inner_sub_right,map_sub,e,sub_self]
  exact hd

theorem missing_transport (x : E) :
    S (missing A x) = missing B (S x) := by
  rw [missing_eq,map_sub,dual_transport S hs T ht ha,ha,missing_eq]

variable {F : E →ₗ[ℂ] E} {G : E' →ₗ[ℂ] E'} (hf : ∀ x, S (F x) = G (S x))
include hf

theorem iteration_transport (j : ℕ) (y : Y) :
    S (iterate A F j y) = iterate B G j (T y) := by
  induction j with
  | zero => simp only [iterate_zero,map_zero]
  | succ j ih =>
    rw [iterate_succ,map_add,dual_transport S hs T ht ha,
      missing_transport S hs T ht ha,hf,ih,iterate_succ]

theorem pullback_transport (j : ℕ) (x : E) :
    S (iterate A F j (A x)) = iterate B G j (B (S x)) := by
  rw [iteration_transport S hs T ht ha hf,ha]

#print axioms XuGap.SharpLow.inner_part
#print axioms XuGap.SharpLow.dual_transport
#print axioms XuGap.SharpLow.missing_transport
#print axioms XuGap.SharpLow.iteration_transport
#print axioms XuGap.SharpLow.pullback_transport

end XuGap.SharpLow
