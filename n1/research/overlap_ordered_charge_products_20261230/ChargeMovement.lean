import GoT.Lib.Move
import ChargeSigns

/-!
# Time and space translations on the smooth domain

We use the argument and lemmas of GoT.Lib.Move and GoT.Proof.ChargeBound.
The last two theorems below differentiate only scalar matrix elements.
-/
noncomputable section
open GoT
open scoped ContDiff InnerProductSpace
namespace LocalCharge
variable {T : Theory}

theorem adjoint_row (h : SYM T) (q : Row) (v w : T.U.smooth) :
    ⟪(w : T.H), (charge T q v : T.H)⟫_ℂ =
      -⟪(charge T (!q.1,q.2) w : T.H), (v : T.H)⟫_ℂ := by
  rcases q with ⟨(_|_),α⟩
  · exact GoT.Move.star_charge h α v w
  exact h.charge_star α v w

theorem move_row (h : SYM T) (q : Row) (x : E4) (v : T.U.smooth) :
    charge T q (T.U.move x v) = T.U.move x (charge T q v) := by
  apply GoT.Move.comm_smooth h _ _ (adjoint_row h q)
  apply GoT.Move.comm_local h _ (vary T q) (row_vacuum (rules_of_sym h) q)
  intro V g
  rw [row_shift (rules_of_sym h),add_sub_cancel_right]

theorem diff_inner (T : Theory) (v w : T.U.smooth) (e : E4) :
    fderiv ℝ (fun x => ⟪(w : T.H), T.U.trans x (v : T.H)⟫_ℂ) 0 e =
      ⟪(w : T.H), (T.U.gen e v : T.H)⟫_ℂ := by
  have hv : ContDiff ℝ ∞ (fun x => T.U.trans x (v : T.H)) := v.2
  let L := (innerSL ℂ (w : T.H)).restrictScalars ℝ
  have hh := L.hasFDerivAt.comp (0 : E4)
    ((hv.differentiable (by simp)) 0).hasFDerivAt
  exact congrArg (fun F : E4 →L[ℝ] ℂ => F e) hh.fderiv

theorem commute_gen (h : SYM T) (q : Row) (e : E4) (v : T.U.smooth) :
    charge T q (T.U.gen e v) = T.U.gen e (charge T q v) := by
  apply GoT.Move.ext_weak
  intro w
  let b := charge T (!q.1,q.2) w
  have eq : (fun x => ⟪(w : T.H),T.U.trans x (charge T q v : T.H)⟫_ℂ) =
      fun x => -⟪(b : T.H),T.U.trans x (v : T.H)⟫_ℂ := by
    funext x
    change ⟪(w : T.H),(T.U.move x (charge T q v) : T.H)⟫_ℂ = _
    rw [← move_row h]
    exact adjoint_row h q _ _
  rw [adjoint_row h, ← diff_inner T (charge T q v) w e, eq, fderiv_neg, ContinuousLinearMap.neg_apply, diff_inner]

#print axioms LocalCharge.adjoint_row
#print axioms LocalCharge.move_row
#print axioms LocalCharge.diff_inner
#print axioms LocalCharge.commute_gen
end LocalCharge
