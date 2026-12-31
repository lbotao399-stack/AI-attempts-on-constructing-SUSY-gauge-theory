import SlopeSelection.Deficit

/-! Use the same list of reflected poles for the slope, top and
vertical guard. Every sum below is divided by the volume exactly once. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open Metric Recon.Moment
open Complex (I)

variable {l r h t V B : ℝ} {f : ℂ → ℂ} {E : Envelope l r h t V B f}

def residues (d : Record E) (z : ℂ) := (∑ i, polar (pole d i) z) / (V : ℂ)

theorem residues_holo (d : Record E) :
    DifferentiableOn ℂ (residues d) (panel l r h) := by
  have a (i : Fin d.q) (_ : i ∈ Finset.univ) :
      DifferentiableOn ℂ (polar (pole d i)) (panel l r h) :=
    (differentiableOn_id.sub_const _).inv (fun _ hz => lower_ne (no_pole d i) hz)
  exact (DifferentiableOn.sum a).div_const _

theorem residues_im (d : Record E) {z : ℂ} (hz : z ∈ panel l r h) :
    (residues d z).im ≤ 0 := by
  rw [residues, Complex.div_ofReal_im, Complex.im_sum]
  exact div_nonpos_of_nonpos_of_nonneg
    (Finset.sum_nonpos fun _ _ => polar_im _ hz.2.1) E.hv.le

theorem residues_re (d : Record E) (x : ℝ) : (residues d x).re =
    (((∑ i, ((x : ℂ) - pole d i)⁻¹) / (V : ℂ)) : ℂ).re := by
  simp only [residues, Complex.div_ofReal_re, Complex.re_sum, polar_re]

theorem residues_top (d : Record E) (x : ℝ) :
    ‖residues d (x + (h : ℂ)*I)‖ ≤ densityCap B / h := by
  have a : ‖∑ i, polar (pole d i) (x + (h : ℂ)*I)‖ ≤ d.q * (1 / h) := by
    simpa using norm_sum_le_of_le Finset.univ
      (fun i _ => polar_bound (pole d i) x E.hh)
  rw [residues, norm_div, Complex.norm_real, Real.norm_of_nonneg E.hv.le]
  refine (div_le_div_of_nonneg_right a E.hv.le).trans ?_
  rw [mul_one_div, div_right_comm]
  exact div_le_div_of_nonneg_right d.count E.hh.le

theorem residues_guard (d : Record E) {x y : ℝ} (hx : x ∈ Icc l r) (hy : 0 < y) :
    ‖residues d (x + (y : ℂ)*I)‖ ≤ crowd d x * y^(-1/4 : ℝ) := by
  have a := norm_sum_le_of_le Finset.univ (fun i _ =>
    polar_weight (no_pole d i x hx) hy)
  rw [residues, norm_div, Complex.norm_real, Real.norm_of_nonneg E.hv.le,
    crowd, div_mul_eq_mul_div, Finset.sum_mul]
  exact div_le_div_of_nonneg_right a E.hv.le

end SlopeSelection

#print axioms SlopeSelection.residues_holo
#print axioms SlopeSelection.residues_im
#print axioms SlopeSelection.residues_re
#print axioms SlopeSelection.residues_top
#print axioms SlopeSelection.residues_guard
