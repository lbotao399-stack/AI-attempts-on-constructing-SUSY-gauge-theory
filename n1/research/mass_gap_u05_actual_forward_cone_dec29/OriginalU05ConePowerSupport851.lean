import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Filter MeasureTheory Set Topology
namespace XuGap.NativeSchwartz
theorem originalU05ConePowerThreshold851 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (p : X → ℝ) (C K d : ℝ)
    (hp : Measurable p) (hpn : ∀ x, 0 ≤ p x) (hC : 0 < C)
    (hd : C < d)
    (hMom : ∀ j : ℕ, Integrable (fun x => p x^(2*j)) μ ∧
      (∫ x, p x^(2*j) ∂μ) ≤ K*C^(2*j)) :
    μ {x | d ≤ p x} = 0 := by
  classical
  let A := {x | d ≤ p x}
  have hA : MeasurableSet A := measurableSet_le measurable_const hp
  have hdpos : 0 < d := hC.trans hd
  have hlow (j : ℕ) : d^(2*j)*(μ A).toReal ≤ K*C^(2*j) := by
    have hDom : ∀ᵐ x ∂μ, A.indicator (fun _ : X => d^(2*j)) x ≤ p x^(2*j) := by
      apply Eventually.of_forall
      intro x
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        exact pow_le_pow_left₀ hdpos.le hx _
      · rw [indicator_of_not_mem hx]
        exact pow_nonneg (hpn x) _
    have hi := integral_mono_ae ((integrable_const _).indicator hA) (hMom j).1 hDom
    rw [integral_indicator hA,integral_const,smul_eq_mul,mul_comm] at hi
    simpa [Measure.real] using hi.trans (hMom j).2
  by_cases hz : μ A = 0
  · exact hz
  exfalso
  have hμpos : 0 < (μ A).toReal := ENNReal.toReal_pos hz (measure_ne_top _ _)
  let r := (d/C)^2
  have hr : 1 < r := by
    have hq : 1 < d/C := (lt_div_iff₀ hC).2 (by simpa using hd)
    dsimp [r]
    nlinarith
  obtain ⟨j,hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually
    (eventually_gt_atTop (K/((μ A).toReal)))).exists
  have hj' : K < r^j*(μ A).toReal := (div_lt_iff₀ hμpos).1 hj
  have hCpow : 0 < C^(2*j) := pow_pos hC _
  have hratio : r^j*C^(2*j) = d^(2*j) := by
    dsimp [r]
    rw [←pow_mul,div_pow]
    field_simp
  have hk := mul_lt_mul_of_pos_right hj' hCpow
  have hcontr : K*C^(2*j) < d^(2*j)*(μ A).toReal := by
    calc
      _ < r^j*(μ A).toReal*C^(2*j) := hk
      _ = d^(2*j)*(μ A).toReal := by rw [mul_comm (r^j) _,mul_assoc,hratio,mul_comm]
  exact not_lt_of_ge (hlow j) hcontr
theorem originalU05ConePowerSupport851 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (p : X → ℝ) (C K : ℝ)
    (hp : Measurable p) (hpn : ∀ x, 0 ≤ p x) (hC : 0 < C)
    (hMom : ∀ j : ℕ, Integrable (fun x => p x^(2*j)) μ ∧
      (∫ x, p x^(2*j) ∂μ) ≤ K*C^(2*j)) :
    ∀ᵐ x ∂μ, p x ≤ C := by
  classical
  have hh : ∀ n : ℕ, ∀ᵐ x ∂μ, p x < C+1/((n:ℝ)+1) := by
    intro n
    apply ae_iff.mpr
    simp only [not_lt]
    exact originalU05ConePowerThreshold851 μ p C K _ hp hpn hC (lt_add_of_pos_right C (by positivity)) hMom
  filter_upwards [ae_all_iff.mpr hh] with x hx
  by_cases hz : p x ≤ C
  · exact hz
  exfalso
  have hn' : 0 < p x-C := sub_pos.mpr (lt_of_not_ge hz)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(p x-C))
  have hsmall : 1/((n:ℝ)+1) < p x-C := by
    apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).2
    have h1 := (div_lt_iff₀ hn').1 hn
    nlinarith
  linarith [hx n]
#print axioms originalU05ConePowerThreshold851
#print axioms originalU05ConePowerSupport851
end XuGap.NativeSchwartz
