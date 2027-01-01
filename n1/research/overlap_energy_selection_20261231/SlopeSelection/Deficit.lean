import SlopeSelection.Envelope

/-! Control the real logarithm by the same endpoint guard that
will pay for the vertical contours. No lower bound on all of I is used. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open Metric Recon.Moment
open Complex (I)

variable {l r h t V B : ℝ} {f : ℂ → ℂ} {E : Envelope l r h t V B f}

def crowd (d : Record E) (x : ℝ) := (∑ i, weight (pole d i) x) / V

theorem crowd_nonneg (d : Record E) (x : ℝ) : 0 ≤ crowd d x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) E.hv.le

theorem base_upper (E : Envelope l r h t V B f) {x : ℝ} (hx : x ∈ Icc l r) :
    Real.log ‖f x‖ ≤ 0 := by
  have u := E.unit.2 _ (base_in E hx)
  rw [Function.comp_apply, chart_back E.ht] at u
  exact Real.log_nonpos (norm_nonneg _) u

theorem factor_point (d : Record E) {x : ℝ} (hx : x ∈ Icc l r) (i : Fin d.q) :
    -Real.log ‖factor (d.a i) (chart E.y t x)‖ ≤
    2 + 2 * t ^ (3/4 : ℝ) * weight (pole d i) x := by
  have ne : chart E.y t x ≠ d.a i := fun e =>
    factors_ne d hx i (by rw [factor, e, sub_self, zero_div])
  refine (factor_cost (d.disk i) (E.range _ (bottom_mem hx E.hh)) ne).trans ?_
  rw [chart_sub _ E.ht, norm_div, Complex.norm_real, Real.norm_of_nonneg E.ht.le,
    Real.div_rpow (norm_nonneg _) E.ht.le, weight, pole, div_eq_mul_inv,
    ← Real.rpow_neg E.ht.le, show -(-3/4 : ℝ) = 3/4 by norm_num]
  exact le_of_eq (by ring)

theorem base_lower (d : Record E) {x : ℝ} (hx : x ∈ Icc l r) :
    -Real.log ‖f x‖ / V ≤
      3 * B + 2 * densityCap B + 2 * t ^ (3/4 : ℝ) * crowd d x := by
  let z := chart E.y t x
  have hz : z ∈ closedBall 0 (1/3) :=
    mem_closedBall_zero_iff.mpr (E.range _ (bottom_mem hx E.hh))
  have g := harnack d.g d.schur d.nz z hz
  have e := d.product z (base_in E hx)
  change f (back E.y t (chart E.y t x)) = _ at e
  rw [chart_back E.ht] at e
  have hn := E.nz x hx
  rw [e, mul_ne_zero_iff] at hn
  have s := Finset.sum_le_sum (s := Finset.univ) fun i _ => factor_point d hx i
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum] at s
  have k := (div_le_iff₀ E.hv).mp d.count
  rw [e, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hn.1) (norm_ne_zero_iff.mpr hn.2),
    norm_prod, Real.log_prod _ _ (fun i _ => norm_ne_zero_iff.mpr (factors_ne d hx i)),
    div_le_iff₀ E.hv, crowd]
  rw [add_mul, mul_assoc _ (_ / V) V, div_mul_cancel₀ _ E.hv.ne']
  dsimp [z] at *
  linarith [d.deficit]

end SlopeSelection

#print axioms SlopeSelection.crowd_nonneg
#print axioms SlopeSelection.base_upper
#print axioms SlopeSelection.factor_point
#print axioms SlopeSelection.base_lower
