import ChargeLimit.GLFaceSmooth

/-! Both variations of the plaquette Hessian are smooth across the radial origin, including the two-leg contact. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {A B D : Type}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {R H : E → ℝ} {U V W : E → Space}
variable {p q : Fin 4} {f g : E → ℂ}

lemma legMixed_s (hr : ContDiffAt ℝ ∞ R x) (hw : ContDiffAt ℝ ∞ W x)
    (l : ℝ) (i m n p q : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => legMixed l i (R y) (W y) m n p q) x := by
  have hp := (transport_s hr hw i m n q).sub (transport_s hr hw i m n p)
  have hm := (transport_s hr hw.neg i m n q).sub (transport_s hr hw.neg i m n p)
  have ha := transport_s hr hw i m n 3
  have hb := transport_s hr hw.neg i m n 3
  exact (((contDiffAt_const.mul hp).mul hm).sub (ha.mul hb)).add
    (contDiffAt_const.mul ((ha.mul hm).add (hb.mul hp)))

lemma seagull_s (hr : ContDiffAt ℝ ∞ R x) (hu : ContDiffAt ℝ ∞ U x)
    (hw : ContDiffAt ℝ ∞ W x) (l : ℝ) (i a b m n : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => seagull l i (R y) (U y) (W y) a b m n) x := by
  unfold seagull
  exact ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
    ((star_s (leg_s hr hu a m n p)).mul (leg_s hr hu b m n q)).mul
      (legMixed_s hr hw l i m n p q)

lemma works_wilson (l : ℝ) (i : Fin 4) (r h : ℝ) (u : Space) :
    Works (wilson l i) r h u := by
  constructor
  intro E _ _ x R H U W y
  refine ⟨fun a b => ?_,fun a b => ?_,fun a b => ?_⟩
  · exact faces_s (F:=fun z m n => star (curl (R z) (U z) a m n) *
      curl (R z) (U z) b m n) fun m n =>
        (star_s (curl_s y.r_s y.u_s a m n)).mul (curl_s y.r_s y.u_s b m n)
  · exact faces_s (F:=fun z => vertex l i (R z) (U z) (W z) a b)
      (vertex_s y.r_s y.u_s y.w_s l i a b)
  exact faces_s (F:=fun z => seagull l i (R z) (U z) (W z) a b)
    (seagull_s y.r_s y.u_s y.w_s l i a b)

lemma works_vector (l : ℝ) (i : Fin 4) (hs : Safe r h u) :
    Works (vector l i) r h u :=
  (works_wilson l i r h u).add (works_completion l i hs)

theorem vector_rules (l : ℝ) (i : Fin 4) (hu : Safe r h u) (hv : Safe r h (u+w)) :
    let V := vector l i
    let Y := V.mul (inverseJet V vectorInv)
    Y.base r h u = 1 ∧ Y.hop r h u w = 0 ∧ Y.both r h u w = 0 :=
  inverse_rules (by rw [vector_flat]; exact vector_inverse hu)
    (by rw [vector_flat]; exact vector_inverse hv)

end ChargeLimit.VectorLoop
