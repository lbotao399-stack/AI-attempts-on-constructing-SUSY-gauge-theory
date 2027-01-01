import ChargeLimit.FlatDet.Distance

/-! Relative determinant inequalities. The upper bound allows zeros, while the lower bound asks only for a scaled left inverse. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatDet

open Matrix
open Schatten (hs)
open Propagator (green flat Clean)
variable {n : Type} [Fintype n] [DecidableEq n] {A B E F U : Matrix n n ℂ}
  {x y t a b m : ℝ} {N : ℕ+} {cut : Paper.Lattice N} {V : GaugeField N}

variable {H G : FieldOp N}

theorem lower (hm : 0 < m) (h : G * (1+H) = 1) (hg : ‖m • G‖ ≤ 1) :
    Real.exp ((Matrix.trace H).re - tax m * hs H ^ 2) ≤ ‖(1+H).det‖ := by
  obtain ⟨U,s,hu,hs,ht,hp,he⟩ := spectrum (1+H)
  have hl (i : Component N) : m ≤ s i := (stretch hu h hg i).trans_eq (hs i).symm
  rw [← hp,← Real.le_log_iff_exp_le (Finset.prod_pos (fun i _ => hm.trans_le (hl i)))]
  exact (sub_le_sub (sum_lower he) (mul_le_mul_of_nonneg_left (displacement he ht)
    (tax_nn m))).trans (price_le s hm hl)

theorem upper (H : FieldOp N) :
    ‖(1+H).det‖ ≤ Real.exp ((Matrix.trace H).re + hs H ^ 2 / 2) := by
  refine (Pressure.det_exp _).trans ?_
  rw [Relative.shifted_square]
  exact Real.exp_le_exp.mpr (by linarith)

lemma lower_price (hm : 0 < m) (h : G * (1+H) = 1) (hg : ‖m • G‖ ≤ 1)
    (ht : ‖Matrix.trace H‖ ≤ a) (hs : hs H ^ 2 ≤ b) :
    Real.exp (-(a + tax m * b)) ≤ ‖(1+H).det‖ := by
  refine le_trans (Real.exp_le_exp.mpr ?_) (lower hm h hg)
  have ha := (abs_le.mp ((Complex.abs_re_le_norm _).trans ht)).1
  linarith only [ha,mul_le_mul_of_nonneg_left hs (tax_nn m)]

lemma upper_price (ht : ‖Matrix.trace H‖ ≤ a) (hs : hs H ^ 2 ≤ b) :
    ‖(1+H).det‖ ≤ Real.exp (a + b/2) :=
  (upper H).trans (Real.exp_le_exp.mpr (add_le_add ((Complex.re_le_norm _).trans ht)
    (by linarith only [hs])))

end ChargeLimit.FlatDet
