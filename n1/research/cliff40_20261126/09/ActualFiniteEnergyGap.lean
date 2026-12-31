import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/- The finite scalar reduction of the actual local-event comparison, not a formalization
   of SU(2), the actual conditional Haar density, Wilson operator, or full chart theorem. -/
namespace Cliff40

-- Summing the original normalized interior tags keeps the same exterior price.
theorem normalized_tag_interval {T : Type*} [Fintype T]
    (weight factor : T → ℝ) (a : ℝ)
    (hw : ∀ t, 0 ≤ weight t) (hs : ∑ t, weight t = 1)
    (hf : ∀ t, a ≤ factor t ∧ factor t ≤ 1) :
    a ≤ ∑ t, weight t * factor t ∧ (∑ t, weight t * factor t) ≤ 1 := by
  constructor
  · calc
      a = ∑ t, weight t * a := by rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ ∑ t, weight t * factor t :=
        Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hf t).1 (hw t))
  · calc
      (∑ t, weight t * factor t) ≤ ∑ t, weight t * 1 :=
        Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hf t).2 (hw t))
      _ = 1 := by simp [hs]

theorem local_event_energy {Ω : Type*} [Fintype Ω]
    (w h : Ω → ℝ) (event : Finset Ω) (p₀ C g d : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hh : ∀ x, 0 ≤ h x)
    (hp : 0 < p₀) (hprob : p₀ ≤ ∑ x ∈ event, w x)
    (hC : 0 ≤ C)
    (hlocal : ∀ x ∈ event, g ≤ C * h x + d) :
    g ≤ C / p₀ * (∑ x, w x * h x) + d := by
  classical
  have ha : (∑ x ∈ event, w x) * (g - d) ≤ C * ∑ x ∈ event, w x * h x := by
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    have hle := hlocal x hx
    calc
      w x * (g - d) ≤ w x * (C * h x) :=
        mul_le_mul_of_nonneg_left (by linarith) (hw x)
      _ = C * (w x * h x) := by ring
  have hb : (∑ x ∈ event, w x * h x) ≤ ∑ x, w x * h x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro x _ _
      exact mul_nonneg (hw x) (hh x))
  have hc : 0 ≤ ∑ x, w x * h x := Finset.sum_nonneg (fun x _ => mul_nonneg (hw x) (hh x))
  by_cases hx : g - d ≤ 0
  · have hnon : 0 ≤ C / p₀ * (∑ x, w x * h x) := mul_nonneg (div_nonneg hC hp.le) hc
    linarith
  · have hpos : 0 ≤ g - d := le_of_lt (lt_of_not_ge hx)
    have hd : p₀ * (g - d) ≤ C * (∑ x, w x * h x) :=
      (mul_le_mul_of_nonneg_right hprob hpos).trans (ha.trans (mul_le_mul_of_nonneg_left hb hC))
    have he : g - d ≤ C * (∑ x, w x * h x) / p₀ :=
      (le_div_iff₀ hp).2 (by simpa [mul_comm] using hd)
    -- use commutative field identity explicitly
    calc
      g ≤ C * (∑ x, w x * h x) / p₀ + d := by
        linarith
      _ = C / p₀ * (∑ x, w x * h x) + d := by ring

-- The event-probability cancellation is valid on the general finite measure
-- (in particular the continuous conditional Haar law), not just finite samples.
open MeasureTheory in
theorem measure_local_event_energy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (h : Ω → ℝ) (event : Set Ω)
    (p₀ C g d : ℝ) (hmeas : MeasurableSet event)
    (hh : ∀ x, 0 ≤ h x) (hi : Integrable h μ)
    (hp : 0 < p₀) (hprob : p₀ ≤ μ.real event) (hC : 0 ≤ C)
    (hlocal : ∀ x ∈ event, g ≤ C * h x + d) :
    g ≤ C / p₀ * (∫ x, h x ∂μ) + d := by
  have ha : (μ.real event) * (g - d) ≤ C * ∫ x in event, h x ∂μ := by
    have hmono : (∫ _ in event, (g - d) ∂μ) ≤
        ∫ x in event, C * h x ∂μ :=
      integral_mono_ae (integrable_const _) (hi.restrict.const_mul C) <|
        (ae_restrict_mem hmeas).mono (fun x hx => by
          have hle := hlocal x hx
          linarith)
    rw [setIntegral_const, smul_eq_mul, integral_const_mul] at hmono
    exact hmono
  have hb : (∫ x in event, h x ∂μ) ≤ ∫ x, h x ∂μ :=
    integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall hh) hi
  have hc : 0 ≤ ∫ x, h x ∂μ := integral_nonneg hh
  by_cases hx : g - d ≤ 0
  · have hnon : 0 ≤ C / p₀ * (∫ x, h x ∂μ) := mul_nonneg (div_nonneg hC hp.le) hc
    linarith
  · have hpos : 0 ≤ g - d := le_of_lt (lt_of_not_ge hx)
    have hd : p₀ * (g - d) ≤ C * (∫ x, h x ∂μ) :=
      (mul_le_mul_of_nonneg_right hprob hpos).trans (ha.trans (mul_le_mul_of_nonneg_left hb hC))
    have he : g - d ≤ C * (∫ x, h x ∂μ) / p₀ :=
      (le_div_iff₀ hp).2 (by simpa [mul_comm] using hd)
    calc
      g ≤ C * (∫ x, h x ∂μ) / p₀ + d := by linarith
      _ = C / p₀ * (∫ x, h x ∂μ) + d := by ring

-- Volume-independent sum: each local event uses its own normalization;
-- overlap is paid through the deterministic local-energy sum hypothesis.
open MeasureTheory in
theorem measure_sum_local_events {Ω B : Type*} [MeasurableSpace Ω] [Fintype B]
    (μ : Measure Ω) [IsFiniteMeasure μ] (h : B → Ω → ℝ)
    (H : Ω → ℝ) (E : B → Set Ω) (g d : B → ℝ) (p C : ℝ)
    (hp : 0 < p)
    (hmeas : ∀ b, MeasurableSet (E b))
    (hh : ∀ b x, 0 ≤ h b x) (hi : ∀ b, Integrable (h b) μ)
    (hH : Integrable H μ)
    (hprob : ∀ b, p ≤ μ.real (E b))
    (hlocal : ∀ b x, x ∈ E b → g b ≤ h b x + d b)
    (hcover : ∀ x, (∑ b, h b x) ≤ C * H x) :
    (∑ b, g b) ≤ C / p * (∫ x, H x ∂μ) + ∑ b, d b := by
  classical
  have bounds : ∀ b, g b ≤ 1 / p * (∫ x, h b x ∂μ) + d b := by
    intro b
    apply measure_local_event_energy μ (h b) (E b) p 1 (g b) (d b)
      (hmeas b) (hh b) (hi b) hp (hprob b) zero_le_one
    intro x hx
    simpa using hlocal b x hx
  have summed := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => bounds b)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at summed
  have eqint : (∑ b, ∫ x, h b x ∂μ) = ∫ x, (∑ b, h b x) ∂μ :=
    (integral_finsetSum Finset.univ (fun b _ => hi b)).symm
  have hsumInt : Integrable (fun x => ∑ b, h b x) μ :=
    integrable_finsetSum Finset.univ (fun b _ => hi b)
  have hInt : (∫ x, (∑ b, h b x) ∂μ) ≤ C * ∫ x, H x ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hsumInt (hH.const_mul C) hcover
  rw [eqint] at summed
  calc
    (∑ b, g b) ≤ 1 / p * (∫ x, (∑ b, h b x) ∂μ) + ∑ b, d b := summed
    _ ≤ 1 / p * (C * ∫ x, H x ∂μ) + ∑ b, d b :=
      add_le_add_left (mul_le_mul_of_nonneg_left hInt (div_nonneg zero_le_one hp.le)) _
    _ = C / p * (∫ x, H x ∂μ) + ∑ b, d b := by ring

-- The final coercivity bound with the local error reserve paid *before* the small probability.
theorem next_pin_gap (n q s grad C p L Cnext d g : ℝ)
    (hn : 0 ≤ n) (hq : 0 ≤ q) (hs : 0 ≤ s)
    (hnext : 0 < Cnext)
    (hlocal : grad ≤ C / p * s + 12 * d^2 * n)
    (hpoincare : n ≤ q + Cnext * grad)
    (hreserve : 24 * Cnext * d^2 ≤ 1)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hg2 : g * (Cnext * (C / p)) ≤ L) :
    g / 2 * n ≤ q + L * s := by
  have htmp : n ≤ q + Cnext * (C / p * s + 12 * d^2 * n) :=
    hpoincare.trans (add_le_add_right (mul_le_mul_of_nonneg_left hlocal hnext.le) q)
  have hhalf : 12 * Cnext * d^2 ≤ 1/2 := by linarith
  have herr := mul_le_mul_of_nonneg_right hhalf hn
  have hbound : n / 2 ≤ q + Cnext * (C / p) * s := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hbound hg0
  have hq' := mul_le_mul_of_nonneg_right hg1 hq
  have hs' := mul_le_mul_of_nonneg_right hg2 hs
  nlinarith

-- Quantitative signed-mass reserve, with exact g0 and positive parameters.
theorem mass_reserve (L p C Cnext gamma : ℝ)
    (hL : 0 < L) (hp : 0 < p) (hC : 0 < C)
    (hnext : 0 < Cnext) (hgamma : 0 < gamma) :
    let g0 := min 1 (L * p / (C * Cnext))
    0 < g0 ∧ ∀ m : ℝ, |m| ≤ g0 * gamma^2 / (2 * L) →
      L * |m| / (2 * gamma^2) ≤ g0 / 4 := by
  dsimp
  constructor
  · exact lt_min zero_lt_one (div_pos (mul_pos hL hp) (mul_pos hC hnext))
  · intro m hm
    have h₁ := (le_div_iff₀ (by positivity : 0 < 2 * L)).1 hm
    apply (div_le_iff₀ (by positivity : 0 < 2 * gamma^2)).2
    nlinarith

-- Independent curved periodic entropy price: two explicit squares.
theorem curved_energy_price (c delta a L p : ℝ) (hp : 0 ≤ p) :
    3 * (c + 4*delta)^2 + 2*p/L^4 * (a*c+(L+4*a)*delta)^2 ≤
    (6+4*p*a^2/L^4)*c^2 + (96+4*p*(L+4*a)^2/L^4)*delta^2 := by
  have h₁ : 0 ≤ 3*(c-4*delta)^2 := by positivity
  have h₂ : 0 ≤ (2*p/L^4)*(a*c-(L+4*a)*delta)^2 := by positivity
  have he :
      (6+4*p*a^2/L^4)*c^2 + (96+4*p*(L+4*a)^2/L^4)*delta^2 -
      (3*(c+4*delta)^2 + 2*p/L^4*(a*c+(L+4*a)*delta)^2) =
      3*(c-4*delta)^2 + (2*p/L^4)*(a*c-(L+4*a)*delta)^2 := by ring
  linarith

#print axioms normalized_tag_interval
#print axioms local_event_energy
#print axioms measure_local_event_energy
#print axioms measure_sum_local_events
#print axioms next_pin_gap
#print axioms mass_reserve
#print axioms curved_energy_price
end Cliff40
