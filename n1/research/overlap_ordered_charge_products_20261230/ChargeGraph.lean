import TraceEnergy
import LocalProfiles

/-!
# A bound at graph order one obtained by tracing over the two spins
-/
noncomputable section
open GoT
open scoped ContDiff InnerProductSpace
namespace LocalCharge
variable {T : Theory}

theorem sum_of_squares (h : Algebra T) (v : T.U.smooth) :
    (‖(T.Q 0 v : T.H)‖^2 + ‖(T.Qb 0 v : T.H)‖^2) +
    (‖(T.Q 1 v : T.H)‖^2 + ‖(T.Qb 1 v : T.H)‖^2) =
      2 * T.a * (⟪(v : T.H), (T.U.P 0 v : T.H)⟫_ℂ).re := by
  have e := congrArg (fun A : Module.End ℂ T.U.smooth =>
    (⟪(v : T.H), (A v : T.H)⟫_ℂ).re) (spin_trace h)
  simp only [LinearMap.add_apply, Submodule.coe_add, inner_add_right, Complex.add_re,
    spin_pairing h, LinearMap.smul_apply, Submodule.coe_smul_of_tower, inner_smul_right] at e
  norm_num [Complex.mul_re, Complex.mul_im] at e
  linarith

theorem norm_at_one (h : Algebra T) (q : Row) (v : T.U.smooth) :
    ‖(charge T q v : T.H)‖ ≤ Real.sqrt T.a * ‖(T.U.energy 1 v : T.H)‖ := by
  have energy : (T.U.energy 1 v : T.H) = (v : T.H) + (T.U.P 0 v : T.H) := by
    rw [PoincareRep.energy,pow_one]; rfl
  have a := h.pos
  have pair : 2 * T.a * (⟪(v : T.H), (T.U.P 0 v : T.H)⟫_ℂ).re ≤
      (Real.sqrt T.a * ‖(T.U.energy 1 v : T.H)‖)^2 := by
    rw [mul_pow, Real.sq_sqrt a.le, energy, norm_add_sq (𝕜 := ℂ)]
    change _ ≤ T.a * (_ + 2 * Complex.re _ + _)
    nlinarith [mul_nonneg a.le (sq_nonneg ‖(v : T.H)‖),
      mul_nonneg a.le (sq_nonneg ‖(T.U.P 0 v : T.H)‖)]
  apply le_of_sq_le_sq _ (by positivity)
  apply le_trans _ pair
  rw [← sum_of_squares h]
  have p := sq_nonneg ‖(T.Q 0 v : T.H)‖
  have r := sq_nonneg ‖(T.Q 1 v : T.H)‖
  have s := sq_nonneg ‖(T.Qb 0 v : T.H)‖
  have t := sq_nonneg ‖(T.Qb 1 v : T.H)‖
  rcases q with ⟨(_|_),b⟩ <;> fin_cases b <;> simp [charge] <;> linarith

#print axioms LocalCharge.sum_of_squares
#print axioms LocalCharge.norm_at_one
end LocalCharge
