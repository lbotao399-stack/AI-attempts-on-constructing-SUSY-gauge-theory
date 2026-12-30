import XuGap.SharpLowSplit

/-!
# Symmetries that can reverse the complex structure

Only additivity, invertibility and the norm are needed for the
orthogonal splitting. In particular this covers antilinear symmetries.
-/

noncomputable section
open LinearMap
namespace XuGap.SharpLow

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    {P : E →ₗ[ℂ] E} {P' : E' →ₗ[ℂ] E'}
    (S : E ≃+ E') (hn : ∀ x, ‖S x‖ = ‖x‖)
    (hp : Orthogonal P) (hp' : Orthogonal P')
    (hk : ∀ x, P x = 0 ↔ P' (S x) = 0)

include hp hk in
theorem project_pair (x : E) : P' (S (P x)) = P' (S x) := by
  have h := (hk _).mp (hp.kill x)
  rw [hidden_apply,map_sub,map_sub,sub_eq_zero] at h
  exact h.symm

include hn hp hp' hk in
theorem frame_initial (x : E) : S (P x) = P' (S x) := by
  have h1 : ‖P' (S x)‖^2 ≤ ‖P x‖^2 := by
    have h := hp'.bound (S (P x))
    rwa [project_pair S hp hk,hn] at h
  have hk' : ∀ y, P' y = 0 ↔ P (S.symm y) = 0 := by
    intro y
    rw [hk,S.apply_symm_apply]
  have h2 : ‖P x‖^2 ≤ ‖P' (S x)‖^2 := by
    have h := hp.bound (S.symm (P' (S x)))
    rw [project_pair S.symm hp' hk',S.symm_apply_apply,← hn (S.symm _),
      S.apply_symm_apply] at h
    exact h
  have h3 := hp'.norm_split (S (P x))
  rw [project_pair S hp hk,hn,h1.antisymm h2] at h3
  have hz := norm_eq_zero.mp (sq_eq_zero_iff.mp (add_left_cancel
    (h3.trans (add_zero _).symm)))
  rw [hidden_apply,project_pair S hp hk,sub_eq_zero] at hz
  exact hz

theorem frame_hidden (h : ∀ x, S (P x) = P' (S x)) (x : E) :
    S (hidden P x) = hidden P' (S x) := by rw [hidden_apply,hidden_apply,map_sub,h]

#print axioms XuGap.SharpLow.project_pair
#print axioms XuGap.SharpLow.frame_initial
#print axioms XuGap.SharpLow.frame_hidden

end XuGap.SharpLow
