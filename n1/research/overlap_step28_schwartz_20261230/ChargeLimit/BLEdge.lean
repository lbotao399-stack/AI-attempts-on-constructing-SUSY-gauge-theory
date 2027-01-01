import ChargeLimit.BLBoundary
import ChargeLimit.BLParts

/-! Shifted detailed balance on active edges and positivity of the reflected edge generator. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Grid

variable {I Ω : Type} {G : Grid I Ω} {i j : I} {x y : Ω} {f g u : Ω → ℝ}
variable {a : I → Ω → ℝ} {w : Ω → ℝ}

lemma Rates.edge_balance (h : G.Rates w a) (i j : I) (u : Ω → ℝ) (x : Ω) :
    w (G.step i (G.step j x)) * G.D i u (G.step j x) * G.D j (G.D i u) x =
      w (G.step i x) * G.shifted a i j x * G.D i u (G.step j x) * G.D j (G.D i u) x := by
  by_cases hx : G.live j x
  · by_cases he : G.live j (G.step i x)
    · rw [G.commute i j,shifted,h.balance he]
    have hij : i = j := by
      by_contra hn
      exact he ((G.transverse (Ne.symm hn) x).mpr hx)
    subst j
    rw [show G.D i u (G.step i x) = 0 from if_neg he]
    ring
  rw [show G.D j (G.D i u) x = 0 from if_neg hx]
  ring

variable [Fintype Ω]

lemma Rates.edge_part (h : G.Rates w a) (i j : I) (u : Ω → ℝ) :
    0 ≤ ∑ x, w (G.step i x) * G.D i u x * G.part (G.shifted a i) j (G.D i u) x := by
  simp only [part,mul_sub,Finset.sum_sub_distrib]
  rw [← Equiv.sum_comp (G.step j)
    (fun x => w (G.step i x) * G.D i u x * G.D j (G.D i u) ((G.step j).symm x)),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_nonneg
  intro x _
  rw [Equiv.symm_apply_apply,h.edge_balance]
  by_cases hx : G.live j x
  · have hp := h.weight (G.step i x)
    have ha : 0 < G.shifted a i j x := h.pos _ _
    rw [show G.D j (G.D i u) x = _ from if_pos hx]
    exact (mul_nonneg (mul_nonneg hp.le ha.le)
      (sq_nonneg (G.D i u (G.step j x) - G.D i u x))).trans_eq (by ring)
  rw [show G.D j (G.D i u) x = 0 from if_neg hx]
  simp

end ChargeLimit.Brascamp.Grid
