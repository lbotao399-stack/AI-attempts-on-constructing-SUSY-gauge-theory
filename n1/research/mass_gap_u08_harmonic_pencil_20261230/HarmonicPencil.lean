import Mathlib.Analysis.Quaternion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A two-by-two harmonic Weyl block over the real quaternions

Finite steps of the proof in this directory, in right-module conventions.
The residual bound applies after row and column permutations. The test for
the reverse implication uses an unnormalised vector, so it works at a zero.
-/

open Quaternion
open scoped RealInnerProductSpace

noncomputable section
namespace HarmonicPencil

/-- The Euclidean unit-vector condition on the right quaternionic module. -/
def UnitPair (s t : ℍ) : Prop := ‖s‖ ^ 2 + ‖t‖ ^ 2 = 1

/-- A nonzero vector witnessing a least singular value at most `η ≥ 0`. -/
def Small (a b c d : ℍ) (η : ℝ) : Prop :=
  ∃ s t : ℍ, 0 < ‖s‖ ^ 2 + ‖t‖ ^ 2 ∧
    ‖a*s + b*t‖ ^ 2 + ‖c*s + d*t‖ ^ 2 ≤ η ^ 2 * (‖s‖ ^ 2 + ‖t‖ ^ 2)

/-- Exact elimination. The inverse sits between the two off-diagonal entries. -/
theorem eliminate (u v w z s t : ℍ) (hu : u ≠ 0) :
    (z - w * u⁻¹ * v) * t = w*s + z*t - w * u⁻¹ * (u*s + v*t) := by
  rw [sub_mul, mul_add (w * u⁻¹), ← mul_assoc _ u s, mul_assoc w u⁻¹ u,
    inv_mul_cancel₀ hu, mul_one, ← mul_assoc _ v t, add_sub_add_left_eq_sub]

/-- Uniform Schur bound on a normalised patch, including a singular matrix. -/
theorem schur_bound (u v w z s t : ℍ) (ε : ℝ)
    (hu : 1 / 10 ≤ ‖u‖) (hv : ‖v‖ ≤ 2) (hw : ‖w‖ ≤ 2)
    (hε : ε ≤ 1 / 20) (hunit : UnitPair s t)
    (h₁ : ‖u*s + v*t‖ ≤ ε) (h₂ : ‖w*s + z*t‖ ≤ ε) :
    ‖z - w * u⁻¹ * v‖ ≤ 882 * ε := by
  have hu' : 0 < ‖u‖ := by linarith
  have hne := norm_pos_iff.mp hu'
  have hi : ‖u⁻¹‖ ≤ 10 := by
    rw [norm_inv, inv_le_iff_one_le_mul₀ hu']
    linarith
  have hst : 1 ≤ ‖s‖ + ‖t‖ := by
    unfold UnitPair at hunit
    nlinarith [mul_nonneg (norm_nonneg s) (norm_nonneg t), norm_nonneg s, norm_nonneg t]
  have hs : ‖u‖ * ‖s‖ ≤ ε + 2 * ‖t‖ := by
    calc
      _ = ‖(u*s + v*t) - v*t‖ := by rw [add_sub_cancel_right, norm_mul]
      _ ≤ ‖u*s + v*t‖ + ‖v*t‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add h₁ (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hv (norm_nonneg t))
  have ht : 1 / 42 ≤ ‖t‖ := by
    nlinarith [mul_le_mul_of_nonneg_right hu (norm_nonneg s)]
  have hw' : ‖w * u⁻¹‖ ≤ 20 := by
    rw [norm_mul]
    nlinarith [mul_le_mul_of_nonneg_right hw (norm_nonneg u⁻¹)]
  calc
    _ = 42 * (‖z - w * u⁻¹ * v‖ * (1 / 42)) := by ring
    _ ≤ 42 * (‖z - w * u⁻¹ * v‖ * ‖t‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (norm_nonneg _)) (by norm_num)
    _ = 42 * ‖w*s + z*t - w * u⁻¹ * (u*s + v*t)‖ := by
      rw [← norm_mul, eliminate u v w z s t hne]
    _ ≤ 42 * (ε + 20 * ε) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (norm_sub_le _ _).trans (add_le_add h₂ ?_)
      rw [norm_mul]
      exact mul_le_mul hw' h₁ (norm_nonneg _) (by norm_num)
    _ = _ := by ring

/-- Homogeneous version for the same predicate used by the sheet example.
No choice of a privileged component of a kernel vector is required. -/
theorem small_schur (u v w z : ℍ) (ε : ℝ)
    (hu : 1 / 10 ≤ ‖u‖) (hv : ‖v‖ ≤ 2) (hw : ‖w‖ ≤ 2)
    (h0 : 0 ≤ ε) (hε : ε ≤ 1 / 20) (h : Small u v w z ε) :
    ‖z - w * u⁻¹ * v‖ ≤ 882 * ε := by
  obtain ⟨s, t, hn, hr⟩ := h
  let R := Real.sqrt (‖s‖^2 + ‖t‖^2)
  have hR : 0 < R := Real.sqrt_pos.mpr hn
  have hsq : R^2 = ‖s‖^2 + ‖t‖^2 := Real.sq_sqrt hn.le
  have hs : UnitPair (R⁻¹ • s) (R⁻¹ • t) := by
    unfold UnitPair
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
      mul_pow, mul_pow, ← mul_add, ← hsq, inv_pow, inv_mul_cancel₀ (by positivity)]
  have row : ∀ a b : ℍ, ‖a*s + b*t‖^2 ≤ ε^2 * (‖s‖^2 + ‖t‖^2) →
      ‖a*(R⁻¹ • s) + b*(R⁻¹ • t)‖ ≤ ε := by
    intro a b he
    rw [mul_smul_comm, mul_smul_comm, ← smul_add, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR), inv_mul_le_iff₀ hR]
    apply le_of_sq_le_sq _ (mul_nonneg hR.le h0)
    rw [mul_pow, hsq, mul_comm]
    exact he
  exact schur_bound u v w z _ _ ε hu hv hw hε hs
    (row u v (by linarith [sq_nonneg ‖w*s + z*t‖]))
    (row w z (by linarith [sq_nonneg ‖u*s + v*t‖]))

/-- The imaginary slice of quaternionic squaring. -/
theorem pure_square (h : ℍ) (hh : h.re = 0) :
    h ^ 2 = -((‖h‖ ^ 2 : ℝ) : ℍ) := by
  have him : h.im = h := by simpa [hh] using re_add_im h
  simpa only [him, normSq_eq_norm_mul_self, sq] using im_sq h

/-- The quadratic Hessian direction on the real hyperplane orthogonal to b.
Writing this plane as Re(h b⁻¹) = 0 avoids choosing a coordinate axis. -/
theorem transverse_square (b h : ℍ) (hb : b ≠ 0) (hh : (h * b⁻¹).re = 0) :
    h * b⁻¹ * h = -(‖h‖ ^ 2 / ‖b‖ ^ 2) • b := by
  calc
    _ = (h * b⁻¹) ^ 2 * b := by
      rw [sq, mul_assoc (h * b⁻¹) (h * b⁻¹) b, mul_assoc h b⁻¹ b,
        inv_mul_cancel₀ hb, mul_one]
    _ = _ := by
      rw [pure_square _ hh, norm_mul, norm_inv, mul_pow, inv_pow,
        ← div_eq_mul_inv, neg_mul, coe_mul_eq_smul, neg_smul]

/-- Lower left entry on the ball where the smooth cutoff is identically one. -/
def lower (b l t : ℝ) (v : ℍ) : ℍ :=
  (b : ℍ)⁻¹ * ((-l * t : ℝ) + ((2 * (‖v‖ ^ 2 - t ^ 2) / l : ℝ) : ℍ) * v)

/-- Real and pure imaginary parts factor through the *same* scalar. -/
theorem sheet_factor (b l t : ℝ) (v : ℍ) (hb : b ≠ 0) (hl : l ≠ 0) (hv : v.re = 0) :
    ((t : ℍ) + v) ^ 2 - (b : ℍ) * lower b l t v =
      ((t ^ 2 - ‖v‖ ^ 2 + l*t : ℝ) : ℍ) * (1 + ((2 / l : ℝ) : ℍ) * v) := by
  have hb' : (b : ℍ) ≠ 0 := fun e => hb (congrArg (fun x : ℍ => x.re) e)
  have hscalar : 2 * t - 2 * (‖v‖ ^ 2 - t ^ 2) / l =
      (t ^ 2 - ‖v‖ ^ 2 + l*t) * (2 / l) := by
    field_simp
    ring
  have hexp : ((t : ℍ) + v) ^ 2 =
      ((t ^ 2 - ‖v‖ ^ 2 : ℝ) : ℍ) + ((2 * t : ℝ) : ℍ) * v := by
    rw [sq, add_mul, mul_add, mul_add, ← sq v, pure_square v hv, ← coe_commutes t v,
      two_mul, coe_add, add_mul, coe_sub, sq t, coe_mul]
    abel
  rw [hexp, lower, ← mul_assoc (b : ℍ), mul_inv_cancel₀ hb', one_mul, mul_add, mul_one,
    ← mul_assoc _ _ v, ← coe_mul, ← hscalar]
  simp only [neg_mul l t, coe_neg, coe_add, coe_sub, sub_mul]
  abel

/-- A test vector (b, -q) controls the full singular-value event from above. -/
theorem test_vector (b η : ℝ) (q c : ℍ) (hb : 0 < b)
    (h : ‖q ^ 2 - (b : ℍ) * c‖ ≤ b * η) : Small q (b : ℍ) c q η := by
  refine ⟨(b : ℍ), -q, ?_, ?_⟩
  · rw [norm_coe, Real.norm_eq_abs, abs_of_pos hb]
    positivity
  · have hsecond : c * (b : ℍ) + q * -q = -(q ^ 2 - (b : ℍ) * c) := by
      rw [coe_commutes b c, sq, mul_neg, neg_sub, sub_eq_add_neg]
    rw [hsecond, norm_neg, ← coe_commutes b q, mul_neg, add_neg_cancel, norm_zero,
      norm_coe, Real.norm_eq_abs, abs_of_pos hb, norm_neg]
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith [sq_nonneg (η * ‖q‖)]

/-- A whole interval about either admissible root gives small singular values.
The hypotheses are the two simple bounds checked on the rectangle in the note. -/
theorem sheet_interval (b l t t₀ η : ℝ) (v : ℍ) (hb : 0 < b) (hl : 0 < l)
    (hv : v.re = 0) (hv' : 2 * ‖v‖ ≤ l) (hroot : t₀ ^ 2 + l*t₀ = ‖v‖ ^ 2)
    (hwidth : |t - t₀| ≤ b * η / (4 * l)) (hsum : |t + t₀ + l| ≤ 2 * l) :
    Small ((t : ℍ) + v) (b : ℍ) (lower b l t v) ((t : ℍ) + v) η := by
  apply test_vector b η _ _ hb
  rw [sheet_factor b l t v hb.ne' hl.ne' hv, norm_mul, norm_coe, Real.norm_eq_abs]
  have hfac : ‖(1 : ℍ) + ((2 / l : ℝ) : ℍ) * v‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [norm_one, norm_mul, norm_coe, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 / l),
      div_mul_eq_mul_div]
    linarith [(div_le_iff₀ hl).mpr (by linarith : 2 * ‖v‖ ≤ 1 * l)]
  have hreal : t ^ 2 - ‖v‖ ^ 2 + l * t = (t - t₀) * (t + t₀ + l) := by
    rw [← hroot]
    ring
  rw [hreal, abs_mul]
  calc
    _ ≤ b * η / (4 * l) * (2 * l) * 2 := by
      exact mul_le_mul (mul_le_mul hwidth hsum (abs_nonneg _) ((abs_nonneg _).trans hwidth))
        hfac (norm_nonneg _) (mul_nonneg ((abs_nonneg _).trans hwidth) (by positivity))
    _ = _ := by field_simp; ring

/-- Every point of the whole three-dimensional base has a nonempty vertical
interval in the sublevel. On this interval the cutoff really is one. -/
theorem tube (b l R η : ℝ) (v : ℍ) (hb : 0 < b) (hl : 0 < l)
    (hR : 0 < R) (hRl : R ≤ l) (he : 0 < η) (he' : η ≤ l*R/b)
    (hv : v.re = 0) (hr : ‖v‖ ≤ R/4) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ t₀ ≤ R/16 ∧ t₀^2 + l*t₀ = ‖v‖^2 ∧
      0 < b*η/(4*l) ∧ ∀ t : ℝ, |t - t₀| ≤ b*η/(4*l) →
        ‖(t : ℍ) + v‖ ≤ R ∧
        Small ((t : ℍ) + v) (b : ℍ) (lower b l t v) ((t : ℍ) + v) η := by
  let u := Real.sqrt (l^2 + 4*‖v‖^2)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu' : u^2 = l^2 + 4*‖v‖^2 := Real.sq_sqrt (by positivity)
  let t₀ := (u - l) / 2
  have ht : 0 ≤ t₀ := by
    have := le_of_sq_le_sq (by nlinarith : l^2 ≤ u^2) hu
    unfold t₀
    linarith
  have hroot : t₀^2 + l*t₀ = ‖v‖^2 := by unfold t₀; nlinarith
  have ht' : t₀ ≤ R/16 := by
    apply le_of_mul_le_mul_left _ hl
    nlinarith [pow_le_pow_left₀ (norm_nonneg v) hr 2, mul_le_mul_of_nonneg_right hRl hR.le]
  have hw : b*η/(4*l) ≤ R/4 := by
    apply (div_le_iff₀ (by positivity : 0 < 4*l)).mpr
    linarith [(le_div_iff₀ hb).mp he']
  refine ⟨t₀, ht, ht', hroot, by positivity, ?_⟩
  intro t hw'
  obtain ⟨htl, htu⟩ := abs_le.mp (hw'.trans hw)
  constructor
  · apply (norm_add_le _ _).trans
    rw [norm_coe, Real.norm_eq_abs]
    have habs : |t| ≤ 5*R/16 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · apply sheet_interval b l t t₀ η v hb hl hv (by linarith) hroot hw'
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end HarmonicPencil

#print axioms HarmonicPencil.eliminate
#print axioms HarmonicPencil.schur_bound
#print axioms HarmonicPencil.small_schur
#print axioms HarmonicPencil.pure_square
#print axioms HarmonicPencil.transverse_square
#print axioms HarmonicPencil.sheet_factor
#print axioms HarmonicPencil.test_vector
#print axioms HarmonicPencil.sheet_interval
#print axioms HarmonicPencil.tube
