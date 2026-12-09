import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field

/-! Finite positive rational bandpass algebra for actual_spectral_candidate §4.
The two pole-insertion recursions build any order/rank numerator; no
Wilson estimate or continuum limit is assumed to be a formalized theorem. -/
namespace D06SpectralBandpass

noncomputable def K (t z : ℝ) := t / (t + z)

/-- Add a distinct pole without increasing the numerator degree. -/
theorem addPoleLow (t v w : ℝ) (ht : 0 < t) (hv : 0 < v) (hw : 0 < w)
    (hd : w ≠ v) : (K t v - K t w) / (w-v) = K t v / (t+w) := by
  unfold K
  field_simp [ne_of_gt (add_pos ht hv), ne_of_gt (add_pos ht hw), sub_ne_zero.mpr hd]
  ring

/-- Add a distinct pole while increasing the numerator degree. -/
theorem addPoleHigh (t v w : ℝ) (ht : 0 < t) (hv : 0 < v) (hw : 0 < w)
    (hd : w ≠ v) :
    (w*K t w - v*K t v)/(w-v) = K t v * K t w := by
  unfold K
  field_simp [ne_of_gt (add_pos ht hv), ne_of_gt (add_pos ht hw), sub_ne_zero.mpr hd]
  ring

/-- The first low pole annihilates constants; a high pole leaves the
coefficient sum unchanged and therefore preserves cancellation once acquired. -/
theorem constantResponse (D v w : ℝ) (h : w ≠ v) :
    (D-D)/(w-v) = 0 ∧ (w*D-v*D)/(w-v) = D := by
  constructor
  · simp
  · field_simp [sub_ne_zero.mpr h]

/-- Each of any finite collection of distinct-nonzero-bin readings can be
given the original same-slice contact and zero-bin thermal static atom
without changing a zero-sum filter. -/
theorem cancelContactStatic {I : Type*} (S : Finset I) (c z G : I → ℝ)
    (D atom : ℝ) (hz : ∀ i ∈ S, z i ≠ 0) (hc : ∑ i ∈ S, c i = 0) :
    ∑ i ∈ S, c i * (D + (if z i = 0 then atom else 0) + G i)
      = ∑ i ∈ S, c i * G i := by
  calc
    _ = ∑ i ∈ S, (c i*D+c i*G i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [hz i hi, mul_add]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hc]; simp

/-- Explicit positive two-bin bandpass normalized by its node separation,
including its coefficient identity on the complete positive half-line. -/
theorem twoBinPositive (t v w : ℝ) (ht : 0 < t) (hv : 0 < v) (hw : 0 < w)
    (hd : w ≠ v) : 0 < (K t v - K t w)/(w-v) := by
  rw [addPoleLow _ _ _ ht hv hw hd]
  exact div_pos (div_pos ht (add_pos ht hv)) (add_pos ht hw)

end D06SpectralBandpass
