import XuGap.SharpLowProject
import XuGap.SharpLowCap

/-!
# The closest compatible input to the true low space

If the observer sees the entire low space at the specified angle,
the sharp solve gives the unique compatible input minimizing the
high component. The proof does not choose a singular frame.
-/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace XuGap.SharpLow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {P L : E →ₗ[ℂ] E} {c : ℝ}
    (hc : 0 < c) (hc' : c < 1)
    (hp : Orthogonal P) (hl : Orthogonal L)
    (ha : ∀ x, ‖hidden P (L x)‖^2 ≤ c^2 * ‖x‖^2)

include hp ha in
theorem no_residual (x : E) :
    hidden P (hidden L (recover hc hc' P L x)) = 0 := by
  have he := lost_part hc hc' L hp x
  rw [clamp_eq_sq _ hc ha] at he
  rw [hidden_apply L,map_sub,he,correction_apply,sub_self]

include hp hl ha in
theorem best_identity (x y : E) (hy : P y = P x) :
    ‖hidden L y‖^2 = ‖hidden L (recover hc hc' P L x)‖^2 +
      ‖hidden L (y - recover hc hc' P L x)‖^2 := by
  let z := recover hc hc' P L x
  have hpz : P (hidden L z) = hidden L z := by
    have h := no_residual hc hc' hp ha x
    rw [hidden_apply,sub_eq_zero] at h
    exact h.symm
  have hzero : P (y - z) = 0 := by
    rw [map_sub,hy,show P z = P x from preserve hc hc' L hp x,sub_self]
  have ho : ⟪hidden L z,hidden L (y-z)⟫_ℂ = 0 := by
    rw [← hl.rest.symm,hl.rest.twice,← hpz,hp.symm,hzero,inner_zero_right]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  rw [← map_add,add_sub_cancel] at h
  simpa only [sq] using h

include hp hl ha in
theorem best_unique (x y : E) (hy : P y = P x)
    (h : ‖hidden L y‖^2 ≤ ‖hidden L (recover hc hc' P L x)‖^2) :
    y = recover hc hc' P L x := by
  rw [best_identity hc hc' hp hl ha x y hy] at h
  have hz : hidden L (y - recover hc hc' P L x) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith only [h]) (sq_nonneg _)))
  rw [hidden_apply,sub_eq_zero] at hz
  have h0 : P (y - recover hc hc' P L x) = 0 := by
    rw [map_sub,hy,preserve hc hc' L hp x,sub_self]
  have he := reproduce hc hc' P L ha _ hz.symm
  rw [recover_zero hc hc' P L _ h0] at he
  exact sub_eq_zero.mp he.symm

#print axioms XuGap.SharpLow.no_residual
#print axioms XuGap.SharpLow.best_identity
#print axioms XuGap.SharpLow.best_unique

end XuGap.SharpLow
