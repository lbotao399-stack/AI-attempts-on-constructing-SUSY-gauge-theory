import GoT.Compat
import GoT.Lib.Move
import GoT.Stmt.LowEnergy
import GoT.Stmt.ChargeBound

/-!
# The charges on bands of bounded energy

The charges commute with translations on local vectors by `variation` and `field_trans`, and on all
smooth vectors by `cyclic` and `charge_star`. The bound is the diagonal of `charge_mixed`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory

namespace GoT.ChargeBound

open Move

variable {T : Theory}

theorem charge_move (h : Core T) (α x) (v : T.U.smooth) :
    T.Q α (T.U.move x v) = T.U.move x (T.Q α v) :=
  comm_smooth h _ _ (star_charge h α) x
    (comm_local h _ _ (h.charge_vacuum α).1 (fun V g => (h.variation α V g).1) x) v

theorem chargeb_move (h : Core T) (α x) (v : T.U.smooth) :
    T.Qb α (T.U.move x v) = T.U.move x (T.Qb α v) :=
  comm_smooth h _ _ (h.charge_star α) x
    (comm_local h _ _ (h.charge_vacuum α).2 (fun V g => (h.variation α V g).2) x) v

set_option synthInstance.maxHeartbeats 200000 in
/-- `‖Q_α v‖² + ‖Q̄_α v‖² = a ⟨v, (H ± P₃) v⟩`. -/
theorem charge_sq (h : Core T) (α) (v : T.U.smooth) :
    ‖(T.Q α v : T.H)‖ ^ 2 + ‖(T.Qb α v : T.H)‖ ^ 2 =
      T.a * ((⟪(v : T.H), (T.U.P 0 v : T.H)⟫_ℂ).re +
        (if α = 0 then 1 else -1) * (⟪(v : T.H), (T.U.P 3 v : T.H)⟫_ℂ).re) := by
  have m : T.Q α (T.Qb α v) + T.Qb α (T.Q α v) =
      -(T.a : ℂ) • (T.U.P 0 v + ((if α = 0 then 1 else -1 : ℝ) : ℂ) • T.U.P 3 v) := by
    have := congrArg (fun A : Module.End ℂ T.U.smooth => A v) (h.charge_mixed α α)
    simp only [LinearMap.add_apply, Module.End.mul_apply] at this
    rw [this]
    fin_cases α <;> simp [Fin.sum_univ_four, pauli]
  have e := congrArg (fun u : T.U.smooth => (⟪(v : T.H), (u : T.H)⟫_ℂ).re) m
  simp only [Submodule.coe_add, Submodule.coe_smul, inner_add_right, inner_smul_right] at e
  rw [star_charge h α (T.Qb α v) v, h.charge_star α (T.Q α v) v, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, ← ofReal_neg] at e
  have n (r : ℝ) : (-((r : ℂ) ^ 2)).re = -r ^ 2 := by rw [← ofReal_pow, neg_re, ofReal_re]
  simp only [add_re, re_ofReal_mul, coe_algebraMap, n] at e
  linarith

theorem bound (LE : Stmt.LowEnergy) (h : Core T) (α) {E : ℝ} (hE : 0 ≤ E) (v : T.U.smooth)
    (hv : (v : T.H) ∈ T.U.low E) :
    ‖(T.Q α v : T.H)‖ ^ 2 + ‖(T.Qb α v : T.H)‖ ^ 2 ≤ 2 * T.a * E * ‖(v : T.H)‖ ^ 2 := by
  obtain ⟨-, -, -, bd⟩ := LE T.H T.U h.spectrum E hE
  have k (μ) : |(⟪(v : T.H), (T.U.P μ v : T.H)⟫_ℂ).re| ≤ E * ‖(v : T.H)‖ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left (bd μ v hv).2 (norm_nonneg (v : T.H))]
  have k0 := (abs_le.mp (k 0)).2
  have k3 := abs_le.mp (k 3)
  rw [charge_sq h, show 2 * T.a * E * ‖(v : T.H)‖ ^ 2 = T.a * (2 * (E * ‖(v : T.H)‖ ^ 2)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ h.a_pos.le
  split_ifs <;> linarith [k3.1, k3.2]

end GoT.ChargeBound

theorem GoT.Proof.ChargeBound :
    GoT.Stmt.LowEnergy → GoT.Stmt.ChargeBound := by
  intro LE T h α
  refine ⟨fun x v => ⟨ChargeBound.charge_move h α x v, ChargeBound.chargeb_move h α x v⟩,
    fun E hE v hv => ?_⟩
  have b := ChargeBound.bound LE h α hE v hv
  exact ⟨Move.low_of_comm T.U _ _ (Move.star_charge h α) (ChargeBound.charge_move h α) E v hv,
    Move.low_of_comm T.U _ _ (h.charge_star α) (ChargeBound.chargeb_move h α) E v hv,
    by linarith [sq_nonneg ‖(T.Qb α v : T.H)‖], by linarith [sq_nonneg ‖(T.Q α v : T.H)‖]⟩
