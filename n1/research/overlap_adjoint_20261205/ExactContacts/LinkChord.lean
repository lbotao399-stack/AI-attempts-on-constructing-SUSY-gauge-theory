import XuGap.ActualU1AdjointAlgebraU01

/-!
# Determinant and squared norm of a radial SU(2) chord
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}

def chord (u : SU2) (t : ℝ) : Mat2 := ((1-t:ℝ):ℂ) • 1 + (t:ℂ) • fundamental u

def scale (u : SU2) (t : ℝ) := 1 - t*(1-t)*‖(1:Mat2)-fundamental u‖^2

theorem chord_det (u : SU2) (t : ℝ) : (chord u t).det = (scale u t : ℂ) := by
  have h : (fundamental u).det = 1 := u.property
  rw [Matrix.det_fin_two] at h
  rw [chord,Matrix.det_fin_two,scale,fundamental_chord_sq]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    Fin.zero_ne_one,one_ne_zero,if_false,if_true]
  push_cast
  rw [←fundamental_trace_real,Matrix.trace_fin_two]
  linear_combination (t:ℂ)^2 * h

theorem chord_square (u : SU2) (t : ℝ) :
    star (chord u t) * chord u t = (scale u t : ℂ) • (1:Mat2) := by
  rw [chord,star_add,star_smul,star_smul,star_one,Complex.star_def,
    Complex.conj_ofReal,Complex.conj_ofReal,add_mul,mul_add,mul_add]
  simp only [smul_mul_assoc,mul_smul_comm,fund_unitaryL,one_mul,mul_one]
  rw [scale,fundamental_chord_sq]
  push_cast
  rw [show star (fundamental u) = _ from eq_sub_of_add_eq' (fundamental_add_star u)]
  module

end ExactContacts.Radial
