import ChargeSigns

/-!
# Spin trace and positivity on the common smooth domain
-/
noncomputable section
open GoT
open scoped InnerProductSpace
namespace LocalCharge
variable {T : Theory}

def squareRow (T : Theory) (α : Fin 2) := T.Q α * T.Qb α + T.Qb α * T.Q α

theorem spin_trace (h : Algebra T) :
    squareRow T 0 + squareRow T 1 = (-2 * T.a : ℂ) • T.U.P 0 := by
  rw [squareRow, squareRow, h.mixed, h.mixed, ← smul_add]
  have tr (μ : Fin 4) : pauli μ 0 0 + pauli μ 1 1 = if μ = 0 then 2 else 0 := by
    fin_cases μ <;> norm_num [pauli, Matrix.one_apply]
  rw [← Finset.sum_add_distrib]
  simp_rw [← add_smul, tr]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_smul]
  congr 1
  ring

theorem spin_pairing (h : Algebra T) (α : Fin 2) (v : T.U.smooth) :
    (⟪(v : T.H), (squareRow T α v : T.H)⟫_ℂ).re =
      -(‖(T.Q α v : T.H)‖^2 + ‖(T.Qb α v : T.H)‖^2) := by
  have eq := h.star α v (T.Qb α v)
  have b := congrArg Complex.re eq
  rw [Complex.neg_re] at b
  change RCLike.re (⟪(T.Qb α v : T.H),(T.Qb α v : T.H)⟫_ℂ) = -RCLike.re (⟪(T.Q α (T.Qb α v) : T.H), (v : T.H)⟫_ℂ) at b
  rw [inner_self_eq_norm_sq, inner_re_symm] at b
  have d := h.star α (T.Q α v) v
  simp only [squareRow, LinearMap.add_apply, Module.End.mul_apply, Submodule.coe_add,
    inner_add_right, Complex.add_re, d, Complex.neg_re]
  change RCLike.re (⟪(v : T.H),(T.Q α (T.Qb α v) : T.H)⟫_ℂ) +
    -RCLike.re (⟪(T.Q α v : T.H), (T.Q α v : T.H)⟫_ℂ) = _
  rw [inner_self_eq_norm_sq]
  linarith

#print axioms LocalCharge.squareRow
#print axioms LocalCharge.spin_trace
#print axioms LocalCharge.spin_pairing
end LocalCharge
