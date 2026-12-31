import ChargeLimit.TailProjector
import ChargeLimit.TailSlope

/-! Read a projector derivative outside a polynomial's support.
Only the two points of the gauge path used in a difference quotient must be safe. -/
noncomputable section
open Paper Matrix Filter YM.CF
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tail
attribute [local instance] YM.CF.opCStarAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {A B : Op n}

theorem entry (k : ℕ) (p q : n) {H : ℝ → Op n} {v : Op n}
    (h : HasDerivAt H v 0) (hs : ∀ᶠ t in 𝓝 (0:ℝ), Safe (H t))
    (he : ∀ᶠ t in 𝓝 (0:ℝ), approxP (H t) k p q = approxP (H 0) k p q) :
    ‖fderiv ℝ projector (H 0) v p q‖ ≤ 65552 * rate^k * ‖v‖ := by
  have ha := hs.self_of_nhds
  have d := (projector_deriv (H 0) (ha.good.trans_lt rho_lt)).1.comp_hasDerivAt 0 h
  have dk : HasDerivAt (fun t => projector (H t) p q)
      (fderiv ℝ projector (H 0) v p q) 0 :=
    (Matrix.entryLinearMap ℝ ℂ p q).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 d
  refine through dk h ?_
  filter_upwards [hs,he] with t ht eq
  have hf : projector (H t) p q - projector (H 0) p q =
      (remainder (H t) k - remainder (H 0) k) p q := by
    simp only [remainder,Matrix.sub_apply,eq,sub_sub_sub_cancel_right]
  rw [hf]
  exact (norm_entry _ _ _).trans (lipschitz ht ha k)

end ChargeLimit.Tail
