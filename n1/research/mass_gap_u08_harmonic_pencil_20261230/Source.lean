import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The unchanged vacuum measure on a controlled harmonic box

These are implications at explicit inputs. The analytic estimates producing
the two exceptional-set volumes and the physical density bounds are external.
-/

open MeasureTheory Set
namespace HarmonicPencil

/-- Bounds for one massive height. The first equality is the squared Cayley
identity, the second uses the same mass aρ as the sea. -/
theorem massive_height (a ρ s c d : ℝ)
    (h : c^2 * (1 + (a*s)^2) = (a*s)^2)
    (hm : d^2 = c^2 + (a*ρ)^2 * (1-c^2)) (hlow : (a*s)^2 ≤ 1) :
    (a*s)^2 / 2 ≤ d^2 ∧ d^2 ≤ a^2 * (s^2 + ρ^2) := by
  have hu : c^2 ≤ (a*s)^2 := by nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg (a*s))]
  have h1 : 0 ≤ 1 - c^2 := sub_nonneg.mpr (hu.trans hlow)
  have hc : (a*s)^2 ≤ 2*c^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hlow (sq_nonneg c)]
  constructor
  · linarith [mul_nonneg (sq_nonneg (a*ρ)) h1]
  · nlinarith [mul_nonneg (sq_nonneg (a*ρ)) (sq_nonneg c)]

/-- A critical massless height forces a small normalised Weyl singular value. -/
theorem critical_height (a s c u : ℝ) (ha : 0 < a) (hu : 0 ≤ u)
    (h : c^2 * (1 + (a*s)^2) = (a*s)^2) (hlow : (a*s)^2 ≤ 1)
    (hc : c^2 ≤ (a*u)^2) : s ≤ 2*u := by
  have h1 : (a*s)^2 / 2 ≤ c^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hlow (sq_nonneg c)]
  have h2 : s^2 ≤ 2*u^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos ha 2)
    nlinarith
  nlinarith [sq_nonneg (s - 2*u)]

/-- Low Pfaffian floor off the product sublevel. -/
theorem low_pf_floor (a s₁ s₂ d₁ d₂ τ : ℝ) (ht : 0 ≤ τ) (hprod : τ ≤ s₁*s₂)
    (h₁ : (a*s₁)^2 / 2 ≤ d₁^2) (h₂ : (a*s₂)^2 / 2 ≤ d₂^2) :
    a^4 * τ^2 / 4 ≤ d₁^2 * d₂^2 := by
  calc
    _ ≤ a^4 * (s₁*s₂)^2 / 4 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hprod 2) (by positivity)) (by norm_num)
    _ = (a*s₁)^2 / 2 * ((a*s₂)^2 / 2) := by ring
    _ ≤ _ := mul_le_mul h₁ h₂ (by positivity) (by positivity)

/-- Cancel the dangerous height without dividing by a possibly vanishing
massless height. The remaining factor retains the size of the second mode. -/
theorem paired_source (a ρ s₂ d₁ d₂ P B : ℝ) (hB : 0 ≤ B)
    (hpair : d₁^2 * P ≤ B) (h₂ : d₂^2 ≤ a^2 * (s₂^2 + ρ^2)) :
    d₁^2 * d₂^2 * P ≤ B * a^2 * (s₂^2 + ρ^2) := by
  calc
    _ = (d₁^2 * P) * d₂^2 := by ring
    _ ≤ B * (a^2 * (s₂^2 + ρ^2)) :=
      mul_le_mul hpair h₂ (sq_nonneg _) hB
    _ = _ := by ring

section Box
variable {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [IsFiniteMeasure μ]

/-- A local cube may lose up to half its volume. The integral on the right
always uses the entire original box with its unmarked vacuum density. -/
theorem vacuum_floor (vac : Θ → ℝ) (box bad : Set Θ) (r A : ℝ)
    (hv : Integrable vac μ) (hn : ∀ x, 0 ≤ vac x)
    (hb : MeasurableSet box) (hd : MeasurableSet bad)
    (hbox : r^4 ≤ μ.real box) (hbad : μ.real bad ≤ r^4 / 2)
    (hA : 0 ≤ A) (hl : ∀ y ∈ box \ bad, A*r^4 ≤ vac y) :
    A*r^8 / 2 ≤ ∫ y, vac y ∂μ := by
  have hgood : r^4 / 2 ≤ μ.real (box \ bad) := by
    rw [measureReal_diff' hd]
    have hm : μ.real box ≤ μ.real (box ∪ bad) := measureReal_mono subset_union_left
    linarith
  calc
    _ = A*r^4 * (r^4 / 2) := by ring
    _ ≤ A*r^4 * μ.real (box \ bad) := mul_le_mul_of_nonneg_left hgood (by positivity)
    _ ≤ ∫ y in box \ bad, vac y ∂μ :=
      setIntegral_ge_of_const_le (hb.diff hd) (measure_ne_top _ _) hl hv.integrableOn
    _ ≤ _ := setIntegral_le_integral hv (Filter.Eventually.of_forall hn)

/-- Transfer the geometric estimate to a marked integral on the same law.
The comparison cube may vary with x. Only a pointwise bound on the marked
density on the critical set is required. -/
theorem fiber_bound (vac src w : Θ → ℝ) (box : Θ → Set Θ) (bad crit : Set Θ)
    (r A B V : ℝ) (hr : 0 < r) (hA : 0 < A) (hB : 0 ≤ B)
    (hv : Integrable vac μ) (hn : ∀ x, 0 ≤ vac x)
    (hs : IntegrableOn src crit μ) (hc : MeasurableSet crit)
    (hd : MeasurableSet bad) (hbad : μ.real bad ≤ r^4 / 2)
    (hvol : μ.real crit ≤ V)
    (hw : ∀ x ∈ crit, 0 ≤ w x)
    (hb : ∀ x ∈ crit, MeasurableSet (box x) ∧ r^4 ≤ μ.real (box x))
    (hl : ∀ x ∈ crit, ∀ y ∈ box x \ bad, A*w x*r^4 ≤ vac y)
    (hp : ∀ x ∈ crit, src x ≤ B*w x) :
    (∫ x in crit, src x ∂μ) ≤ (V * (2*B/(A*r^8))) * ∫ y, vac y ∂μ := by
  let Z := ∫ y, vac y ∂μ
  have hz : 0 ≤ Z := integral_nonneg hn
  have hmajor : ∀ x ∈ crit, src x ≤ 2*B/(A*r^8) * Z := by
    intro x hx
    have hvac : A*w x*r^8 / 2 ≤ Z := vacuum_floor μ vac (box x) bad r (A*w x)
      hv hn (hb x hx).1 hd (hb x hx).2 hbad (mul_nonneg hA.le (hw x hx)) (hl x hx)
    apply (hp x hx).trans
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < A*r^8)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hvac hB]
  calc
    _ ≤ ∫ _ in crit, 2*B/(A*r^8) * Z ∂μ :=
      setIntegral_mono_on hs (integrable_const _) hc hmajor
    _ = μ.real crit * (2*B/(A*r^8) * Z) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ V * (2*B/(A*r^8) * Z) := mul_le_mul_of_nonneg_right hvol (by positivity)
    _ = _ := by rw [mul_assoc]

end Box

/-- Combine complete fibres without using a separately normalised source. -/
theorem sum_fibers {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (N Z : Y → ℝ) (K total : ℝ) (hK : 0 ≤ K)
    (hn : Integrable N ν) (hz : Integrable Z ν)
    (h : ∀ y, N y ≤ K * Z y) (ht : (∫ y, Z y ∂ν) ≤ total) :
    (∫ y, N y ∂ν) ≤ K * total := by
  calc
    _ ≤ ∫ y, K * Z y ∂ν := integral_mono hn (hz.const_mul K) h
    _ = K * ∫ y, Z y ∂ν := integral_const_mul K Z
    _ ≤ _ := mul_le_mul_of_nonneg_left ht hK

end HarmonicPencil

#print axioms HarmonicPencil.massive_height
#print axioms HarmonicPencil.critical_height
#print axioms HarmonicPencil.low_pf_floor
#print axioms HarmonicPencil.paired_source
#print axioms HarmonicPencil.vacuum_floor
#print axioms HarmonicPencil.fiber_bound
#print axioms HarmonicPencil.sum_fibers
