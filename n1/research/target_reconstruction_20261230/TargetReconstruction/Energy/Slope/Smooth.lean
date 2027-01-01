import TargetReconstruction.Energy.Slope.Envelope

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Smooth.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 The derivative left after subtracting the bare poles is bounded
on the entire panel in physical coordinates, uniformly in volume. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open Metric Recon.Moment
open Complex (I)

variable {l r h t V B : ℝ} {f : ℂ → ℂ} {E : Envelope l r h t V B f}

def smooth (d : Record E) (z : ℂ) :=
  ((∑ i, regular (d.a i) (chart E.y t z)) / (V : ℂ) +
    logDeriv d.g (chart E.y t z) / (V : ℂ)) / (t : ℂ)

theorem smooth_bound (d : Record E) {z : ℂ} (hz : z ∈ panel l r h) :
    ‖smooth d z‖ ≤ regularCap t B := by
  let w := chart E.y t z
  have hs : ‖∑ i, regular (d.a i) w‖ ≤ d.q * (2 : ℝ) := by
    simpa using norm_sum_le_of_le Finset.univ (fun i _ => regular_bound (d.disk i) (E.range z hz))
  rw [smooth, norm_div, Complex.norm_real, Real.norm_of_nonneg E.ht.le, regularCap]
  apply div_le_div_of_nonneg_right _ E.ht.le
  refine (norm_add_le _ _).trans (add_le_add ?_
    (residual d.schur d.nz E.hv d.deficit (E.range z hz)))
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg E.hv.le]
  refine (div_le_div_of_nonneg_right hs E.hv.le).trans ?_
  rw [mul_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left d.count (by norm_num)

theorem smooth_holo (d : Record E) : DifferentiableOn ℂ (smooth d) (panel l r h) := by
  have c := (chart_diff E.y t).differentiableOn (s := panel l r h)
  have dg := d.schur.1
  have b : DifferentiableOn ℂ (fun z => logDeriv d.g (chart E.y t z)) (panel l r h) := by
    have m : MapsTo (chart E.y t) (panel l r h) (ball 0 1) :=
      fun z hz => mem_ball_zero_iff.mpr (lt_of_le_of_lt (E.range z hz) (by norm_num))
    apply ((dg.deriv isOpen_ball).comp c m).div (dg.comp c m)
    exact fun z hz => d.nz _ (mem_closedBall_zero_iff.mpr
      (le_trans (E.range z hz) (by norm_num)))
  have a (i : Fin d.q) (_ : i ∈ Finset.univ) :
      DifferentiableOn ℂ (fun z => regular (d.a i) (chart E.y t z)) (panel l r h) :=
    (differentiableOn_const _).div ((differentiableOn_const _).sub
      ((differentiableOn_const _).mul c)) (fun z hz => den (d.disk i) (E.range z hz))
  exact (((DifferentiableOn.fun_sum a).div_const _).add (b.div_const _)).div_const _

end SlopeSelection
