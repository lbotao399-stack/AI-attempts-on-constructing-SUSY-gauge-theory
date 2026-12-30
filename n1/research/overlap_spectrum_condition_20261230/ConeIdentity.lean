import ConeClaim
import ConeMean

/-!
# The mixed anticommutator as a two-by-two matrix of expectations
-/
noncomputable section
open scoped ComplexOrder ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace SUSYCone
variable {T : Theory}

theorem partner (h : Charges T) (i : Fin 2) (x y : T.U.smooth) :
    ⟪(x : T.H), (T.Q i y : T.H)⟫_ℂ = -⟪(T.Qb i x : T.H), (y : T.H)⟫_ℂ := by
  rw [← inner_conj_symm, ← neg_eq_iff_eq_neg.mpr (h.charge_star i x y), map_neg, inner_conj_symm]

theorem identity (h : Charges T) (v : T.U.smooth) (i j : Fin 2) :
    ((T.a : ℂ) • mink (mean T v)) i j =
      ⟪(T.Qb i v : T.H),(T.Qb j v : T.H)⟫_ℂ + ⟪(T.Q j v : T.H),(T.Q i v : T.H)⟫_ℂ := by
  have e := congrArg (fun f : Module.End ℂ T.U.smooth => ⟪(v : T.H),(f v : T.H)⟫_ℂ)
    (h.charge_mixed i j)
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum, inner_add_right,
    inner_smul_right, inner_sum, partner h i v, h.charge_star j _ v] at e
  simp only [mink, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, mean_real]
  simp only [mul_comm (pauli _ _ _)] at e
  linear_combination e

#print axioms SUSYCone.partner
#print axioms SUSYCone.identity
end SUSYCone
