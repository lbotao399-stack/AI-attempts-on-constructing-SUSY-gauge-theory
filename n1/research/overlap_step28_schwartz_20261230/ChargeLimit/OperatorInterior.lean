import ChargeLimit.OperatorDirection

/-! An interior rate at one real displacement gives the
derivative along the whole damped orbit. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
open Physical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K : Flow E} {s t r : ℝ} {μ : Fin 4} {d : X}

namespace Flow
variable (K : Flow E)

theorem line_move (ht : 0 < t) (d : X) (u : E) :
    HasDerivAt (fun r : ℝ => K.move t (r • d) u) (K.rate t d u) 0 := by
  simpa only [line,mul_one,one_smul,real_line,move] using K.directional ht d u 1

end Flow

namespace Nondegenerate
variable (h : Nondegenerate K)
include h

lemma shift_move (ht : 0 < t) (d : X) (u : E) (r s : ℝ) :
    h.rep.op (r • d) (K.move t ((s-r) • d) u) = K.move t (s • d) u := by
  rw [h.realizes.front ht,h.realizes.front ht,mul_apply_eq_comp,
    ← mul_apply_eq_comp,← h.rep.op_add,← add_smul,add_sub_cancel]
  rfl

lemma move_deriv (ht : 0 < t) (d : X) (u : E) (r : ℝ) :
    HasDerivAt (fun s : ℝ => K.move t (s • d) u)
      (h.rep.op (r • d) (K.rate t d u)) r := by
  have hs := (K.line_move ht d u).scomp_of_eq r
    ((hasDerivAt_id' r).sub_const r) (sub_self r).symm
  rw [one_smul] at hs
  have hd := ((h.rep.op (r • d)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r hs
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s => (h.shift_move ht d u r s).symm)

theorem step_deriv {u v : E} (ht : 0 < t)
    (hD : K.rate t d u = I • K.act (Heat.tick t) v) (r : ℝ) :
    HasDerivAt (fun s : ℝ => K.move t (s • d) u) (I • K.move t (r • d) v) r := by
  have he := h.move_deriv ht d u r
  rw [hD,map_smul,← mul_apply_eq_comp,← h.realizes.front ht] at he
  exact he

end Nondegenerate
end ChargeLimit.Heat
