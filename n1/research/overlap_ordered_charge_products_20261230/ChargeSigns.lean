import SmoothOperators

/-!
# The signs of the two global charge rows

The dotted row in the given frame is the negative adjoint.
Only the displayed algebra on smooth vectors is used.
-/
noncomputable section
open GoT
open scoped InnerProductSpace
namespace LocalCharge
variable {T : Theory}

structure Algebra (T : Theory) : Prop where
  pos : 0 < T.a
  star : ∀ α (v w : T.U.smooth),
    ⟪(w : T.H), (T.Qb α v : T.H)⟫_ℂ = -⟪(T.Q α w : T.H), (v : T.H)⟫_ℂ
  undotted : ∀ α β, T.Q α * T.Q β + T.Q β * T.Q α = 0
  mixed : ∀ α β, T.Q α * T.Qb β + T.Qb β * T.Q α =
    -(T.a : ℂ) • ∑ μ, pauli μ α β • T.U.P μ

theorem algebra_of_sym (h : SYM T) : Algebra T :=
  ⟨h.a_pos,h.charge_star,h.charge_anti,h.charge_mixed⟩

theorem Algebra.dotted (h : Algebra T) (α β : Fin 2) :
    T.Qb α * T.Qb β + T.Qb β * T.Qb α = 0 := by
  apply LinearMap.ext
  intro v
  let w := (T.Qb α * T.Qb β + T.Qb β * T.Qb α) v
  suffices z : ∀ u : T.U.smooth, ⟪(u : T.H), (w : T.H)⟫_ℂ = 0 from
    Subtype.ext ((inner_self_eq_zero (𝕜 := ℂ)).mp (z w))
  intro u
  have eq : T.Q β (T.Q α u) + T.Q α (T.Q β u) = 0 :=
    DFunLike.congr_fun (h.undotted β α) u
  have pair := congrArg (fun x : T.U.smooth => ⟪(x : T.H), (v : T.H)⟫_ℂ) eq
  simp only [Submodule.coe_add, inner_add_left, Submodule.coe_zero, inner_zero_left] at pair
  simp only [w,LinearMap.add_apply, Module.End.mul_apply, Submodule.coe_add,
    inner_add_right, h.star, neg_neg]
  exact pair

#print axioms LocalCharge.Algebra
#print axioms LocalCharge.algebra_of_sym
#print axioms LocalCharge.Algebra.dotted
end LocalCharge
