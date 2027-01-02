import ExactContacts.MassOrder
import ExactContacts.SpectralPair

/-!
# The vacuum and four-mode sector fit under one positive mass
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open Matrix

omit [NeZero n] in
section

variable {D : Op n} {m : ℝ}

theorem deflated_comparison (h : IsUnit (deformed D m)) :
    IsUnit (deformed (D + zeroProjection D) m) := by
  have e := ((isUnit_iff_isUnit_det _).mp h).ne_zero
  rw [mass_power] at e
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp e).1)

theorem four_magnitude (a : nullity D = 4) (m : ℝ) :
    magnitude (deformed D m) =
      m^2 * magnitude (deformed (D + zeroProjection D) m) := by
  rw [magnitude,mass_power,a,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,show |m|^4 = (m^2)^2 by rw [←sq_abs m]; ring,
    Real.sqrt_mul (norm_nonneg _),Real.sqrt_sq (sq_nonneg _),mul_comm]
  rfl

theorem vanished (a : nullity D = 4) : magnitude D = 0 := by
  simpa only [deformed_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] using four_magnitude a 0

theorem magnitude_le (w : Balanced D) (e : IsUnit (deformed D m)) :
    magnitude D ≤ magnitude (deformed D m) := by
  apply Real.sqrt_le_sqrt
  simpa only [deformed_zero] using compare_mass w
    (show (0:ℝ)^2 ≤ m^2 by simpa using sq_nonneg m) e

theorem mass_lower (w : Balanced D) (e : IsUnit (deformed D m)) :
    magnitude D + m^2 * unitMass D ≤ magnitude (deformed D m) := by
  unfold unitMass
  split
  next h =>
    rw [vanished h.1,zero_add,four_magnitude h.1]
    exact mul_le_mul_of_nonneg_left (magnitude_le w.lift (deflated_comparison e)) (sq_nonneg _)
  rw [mul_zero,add_zero]
  exact magnitude_le w e

theorem deformed_one (D : Op n) : deformed D 1 = 1 := by
  simp [deformed]

theorem mass_upper (w : Balanced D) (p : 0 ≤ m) (q : m ≤ 1) :
    magnitude (deformed D m) ≤ 1 := by
  have h : IsUnit (deformed D 1) := by rw [deformed_one]; exact isUnit_one
  have e := compare_mass w (pow_le_pow_left₀ p q 2) h
  rw [deformed_one,det_one,norm_one] at e
  exact Real.sqrt_le_one.mpr e

end

end ExactContacts.Marked
