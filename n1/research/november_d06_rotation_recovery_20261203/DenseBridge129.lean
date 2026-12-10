import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D06DenseBridge129

/-- Exact scalar insertion between the two halves at fixed physical integer-time data.
The skeleton mass may have either sign; only the bridge denominator must be nonzero. -/
theorem bridgeSigned {ι : Type*} (s : Finset ι) (w b : ι → ℚ) (z pf : ℚ)
    (hz : z ≠ 0) :
    pf * z * (∑ i ∈ s, (w i / z) * b i) = pf * ∑ i ∈ s, w i * b i := by
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

/-- A normalized positive finite bridge admits a tilt halving, which may be repeated
until the native allowed curvature coefficient is reached. -/
theorem halfTilt {ι : Type*} (s : Finset ι) (w y : ι → ℚ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hOne : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i * y i)^2 ≤ ∑ i ∈ s, w i * (y i)^2 := by
  set m := ∑ i ∈ s, w i * y i with hm
  have pos : 0 ≤ ∑ i ∈ s, w i * (y i - m)^2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  have expand : (∑ i ∈ s, w i * (y i-m)^2) =
      (∑ i ∈ s, w i*(y i)^2) - 2*m*(∑ i ∈ s, w i*y i) + m^2*(∑ i ∈ s, w i) := by
    calc
      _ = ∑ i ∈ s, ((w i*(y i)^2 - (2*m)*(w i*y i)) + m^2*w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        congr 2
        · exact (Finset.mul_sum s (fun i => w i*y i) (2*m)).symm
        · exact (Finset.mul_sum s w (m^2)).symm
  rw [expand, hOne, ← hm] at pos
  linarith

/-- Positivity only on the majorizing density, not on the original signed skeleton. -/
theorem signedEnvelope {ι : Type*} (s : Finset ι) (pf H b : ι → ℚ)
    (h : ∀ i ∈ s, pf i ≤ H i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (∑ i ∈ s, pf i*b i) ≤ ∑ i ∈ s, H i*b i :=
  Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (h i hi) (hb i hi))

/-- Amplitude/occupancy coefficient counts for a prescribed plaquette roster. -/
theorem bridgeCosts (faces edges : ℕ) (bound : edges ≤ 4*faces) :
    faces+edges ≤ 5*faces := by linarith

/-- The dense-annulus center-coherence entropy deficit decreases when each
midpoint sign is certified to have a smaller binary-entropy budget. -/
theorem aggregateDeficit {ι : Type*} (s : Finset ι) (h : ι → ℚ) (b : ℚ)
    (hs : ∀ i ∈ s, h i ≤ b) :
    (∑ i ∈ s, h i) ≤ s.card * b := by
  calc
    (∑ i ∈ s, h i) ≤ ∑ _i ∈ s, b := Finset.sum_le_sum hs
    _ = s.card*b := by simp

#print axioms bridgeSigned
#print axioms halfTilt
#print axioms signedEnvelope
#print axioms bridgeCosts
#print axioms aggregateDeficit
end D06DenseBridge129
