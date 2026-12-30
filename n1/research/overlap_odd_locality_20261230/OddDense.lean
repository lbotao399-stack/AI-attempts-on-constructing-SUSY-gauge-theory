import OddClaim
import OddSlide

/-!
# Extending an adjointable identity from local vectors using cyclicity at zero energy order
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open CurrentBalance

theorem total (c : Cyclic T) (w : T.U.smooth)
    (e : ∀ z ∈ T.localVectors, ⟪(w : T.H),(z : T.H)⟫_ℂ = 0) : w = 0 := by
  apply Subtype.ext
  change (w : T.H) = 0
  apply norm_eq_zero.mp
  by_contra h
  have p : 0 < ‖(w : T.H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
  obtain ⟨z,hz,k⟩ := c w 0 _ p
  rw [PoincareRep.energy,pow_zero, Module.End.one_apply, Submodule.coe_sub] at k
  have l := norm_inner_le_norm (𝕜 := ℂ) (w : T.H) ((w : T.H) - z)
  rw [inner_sub_right, e _ hz, sub_zero, inner_self_eq_norm_sq_to_K, norm_pow] at l
  have r := mul_lt_mul_of_pos_left k p
  rw [RCLike.norm_ofReal,abs_norm,sq] at l
  exact (not_lt_of_ge l) r

theorem extend_zero (c : Cyclic T) (A B : Module.End ℂ T.U.smooth)
    (u : IsAdj (T := T) A B) (e : ∀ z ∈ T.localVectors, A z = 0) : A = 0 := by
  have b : B = 0 := by
    refine LinearMap.ext fun w => total c (B w) ?_
    intro z hz
    rw [← u, e _ hz, Submodule.coe_zero, inner_zero_right]
  refine LinearMap.ext fun v => Move.ext_weak T.U fun w => ?_
  rw [u, b]
  simp

theorem adj_pair (d : Data T) (V W : T.L) (f g : Test) :
    IsAdj (T := T) (pair T V W f g)
      (pair T (T.star V) (T.star W) (Deriv.cj f) (Deriv.cj g)) := by
  have a : IsAdj (T := T) (T.field V f) (T.field (T.star V) (Deriv.cj f)) :=
    d.field_star _ _ _ (Deriv.cj_apply f)
  have b : IsAdj (T := T) (T.field W g) (T.field (T.star W) (Deriv.cj g)) :=
    d.field_star _ _ _ (Deriv.cj_apply g)
  intro v w
  simp only [pair, LinearMap.add_apply, Submodule.coe_add, inner_add_left, inner_add_right]
  rw [a.mul b v w,b.mul a v w,add_comm]

#print axioms OddLocal.total
#print axioms OddLocal.extend_zero
#print axioms OddLocal.adj_pair
end OddLocal
