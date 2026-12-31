import SlopeSelection.Trace

/-! Translate both lifts by exactly the same real constant. The
extra real part protects the fractional powers on the closed panel. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open Metric Recon.Moment
open Complex (I)

variable {l r h t V B : ℝ} {f : ℂ → ℂ} {E : Envelope l r h t V B f}

def lift (d : Record E) (z : ℂ) : ℂ :=
  ((1 + regularCap t B : ℝ) : ℂ) + I * (residues d z + smooth d z)

def heightCap (h t B : ℝ) := 1 + 2 * regularCap t B + densityCap B / h
def constantCap (t B : ℝ) := 1 + 2 * regularCap t B + 3 * B + 2 * densityCap B
def polePrice (t : ℝ) := 1 + 2 * t ^ (3/4 : ℝ)
def guard (d : Record E) (x : ℝ) := constantCap t B + polePrice t * crowd d x

theorem lift_holo (d : Record E) :
    DifferentiableOn ℂ (lift d) (panel l r h) :=
  (differentiableOn_const _).add ((differentiableOn_const _).mul
    ((residues_holo d).add (smooth_holo d)))

theorem lift_re (d : Record E) {z : ℂ} (hz : z ∈ panel l r h) :
    1 ≤ (lift d z).re := by
  rw [lift, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.add_im]
  linarith [residues_im d hz, (Complex.im_le_norm _).trans (smooth_bound d hz)]

theorem lift_im (d : Record E) {x : ℝ} (hx : x ∈ Icc l r) :
    (lift d x).im = (logDeriv f x).re / V := by
  rw [lift, Complex.add_im, Complex.ofReal_im, zero_add, Complex.I_mul_im]
  exact trace_real d hx

theorem lift_norm (d : Record E) {z : ℂ} (hz : z ∈ panel l r h) :
    ‖lift d z‖ ≤ 1 + 2 * regularCap t B + ‖residues d z‖ := by
  have hh := regular_nonneg E.ht E.hb
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith [norm_add_le (residues d z) (smooth d z), smooth_bound d hz]

theorem lift_top (d : Record E) {x : ℝ} (hx : x ∈ Icc l r) :
    ‖lift d (x + (h : ℂ)*I)‖ ≤ heightCap h t B :=
  (lift_norm d (pt_mem hx (right_mem_Icc.mpr E.hh.le))).trans
    (add_le_add le_rfl (residues_top d x))

theorem guard_price (d : Record E) (x : ℝ) :
    1 + 2 * regularCap t B + crowd d x ≤ guard d x := by
  unfold guard constantCap polePrice
  linarith [E.hb, density_nonneg E.hb, mul_nonneg (Real.rpow_nonneg E.ht.le (3/4))
    (crowd_nonneg d x)]

theorem lift_guard (d : Record E) {x y : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Ioc 0 h) :
    ‖lift d (x + (y : ℂ)*I)‖ ≤ guard d x * y ^ (-1/4 : ℝ) := by
  have he := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy.1 (hy.2.trans E.small)
    (show (-1/4 : ℝ) ≤ 0 by norm_num)
  refine (lift_norm d (pt_mem hx (Ioc_subset_Icc_self hy))).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (guard_price d x)
    (Real.rpow_nonneg hy.1.le _))
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right
    (by linarith [regular_nonneg E.ht E.hb]) he) (residues_guard d hx hy.1)

theorem guard_nonneg (d : Record E) (x : ℝ) : 0 ≤ guard d x := by
  linarith [guard_price d x, regular_nonneg E.ht E.hb, crowd_nonneg d x]

theorem guard_log (d : Record E) {x : ℝ} (hx : x ∈ Icc l r) :
    -Real.log ‖f x‖ / V ≤ guard d x := by
  unfold guard constantCap polePrice
  linarith [base_lower d hx, regular_nonneg E.ht E.hb, crowd_nonneg d x]

end SlopeSelection

#print axioms SlopeSelection.lift_holo
#print axioms SlopeSelection.lift_re
#print axioms SlopeSelection.lift_im
#print axioms SlopeSelection.lift_norm
#print axioms SlopeSelection.lift_top
#print axioms SlopeSelection.guard_price
#print axioms SlopeSelection.lift_guard
#print axioms SlopeSelection.guard_nonneg
#print axioms SlopeSelection.guard_log
