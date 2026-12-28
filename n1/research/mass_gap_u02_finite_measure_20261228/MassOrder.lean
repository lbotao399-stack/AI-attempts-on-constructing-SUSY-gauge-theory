import XuGap.MassDilation
import XuGap.ModeSaturation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# The exact power of the bare mass in the original Pfaffian
-/

variable (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig)
variable {P : Op r.geometry.n} {j : ℕ}

theorem complex_half_power {m : ℝ} (hm : m ≠ 0) :
    ∃ t : ℂ, t ≠ 0 ∧ t*t = (m:ℂ) := by
  refine ⟨Complex.exp (Complex.log (m:ℂ) / 2),Complex.exp_ne_zero _,?_⟩
  rw [← Complex.exp_add,add_halves,Complex.exp_log (Complex.ofReal_ne_zero.mpr hm)]

theorem mass_order (ha : gaugeDensity r.beta U ≠ 0) (p : ZeroProjection (hermD U) P)
    (h : modeCount r U = 2*j) :
    vacuum U = fun m : ℝ => (m:ℂ)^j * residual U P m := by
  apply Continuous.ext_on (dense_compl_singleton (0:ℝ)) (vacuum_continuous U)
    ((Complex.continuous_ofReal.pow _).mul (residual_continuous U P))
  intro m hm
  have eq : P.trace = ((2*j:ℕ):ℂ) := by rw [p.trace,← count_herm r U,h]
  obtain ⟨t,ht,he⟩ := complex_half_power (show m ≠ 0 from hm)
  rw [p.vacuum_dilation r.beta ha eq he ht,pow_mul,pow_two,he]

theorem residual_real (ha : gaugeDensity r.beta U ≠ 0) (p : ZeroProjection (hermD U) P)
    (h : modeCount r U = 2*j) (m : ℝ) :
    ((residual U P m).re:ℂ) = residual U P m := by
  have hc := residual_continuous U P
  have e : (fun x => ((residual U P x).re:ℂ)) = residual U P := by
    apply Continuous.ext_on (dense_compl_singleton (0:ℝ))
      (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hc)) hc
    intro x hx
    apply Complex.conj_eq_iff_re.mp
    have t := vacuum_real r.beta U x r.geometry.even ha
    rw [mass_order r U ha p h,map_mul,map_pow,Complex.conj_ofReal] at t
    exact mul_left_cancel₀ (pow_ne_zero j (Complex.ofReal_ne_zero.mpr (show x ≠ 0 from hx))) t
  exact congrFun e m

theorem residual_positive (ha : gaugeDensity r.beta U ≠ 0) (p : ZeroProjection (hermD U) P)
    (h : modeCount r U = 2*j) (m : ℝ) (hm : 0 < m) :
    0 < (residual U P m).re := by
  have e := vacuum_positive r.beta U r.geometry.even ha m hm
  rw [mass_order r U ha p h] at e
  change 0 < ((m:ℂ)^j * residual U P m).re at e
  rw [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at e
  exact (mul_pos_iff_of_pos_left (pow_pos hm j)).mp e

theorem residual_at_zero (ha : gaugeDensity r.beta U ≠ 0) (p : ZeroProjection (hermD U) P)
    (h : modeCount r U = 2*j) : 0 < (residual U P 0).re := by
  have hn : (0:ℝ) ∈ closure (Set.Ioi (0:ℝ)) := by simp [closure_Ioi]
  have l : 0 ≤ (residual U P 0).re :=
    ContinuousWithinAt.closure_le hn continuousWithinAt_const
      (Complex.continuous_re.comp (residual_continuous U P)).continuousWithinAt
      (fun m hm => (residual_positive r U ha p h m hm).le)
  apply l.lt_of_ne
  intro hz
  apply p.residual_nonzero r.beta ha r.geometry.even
  rw [← residual_real r U ha p h 0,← hz,Complex.ofReal_zero]

#print axioms XuGap.OriginalMeasure.complex_half_power
#print axioms XuGap.OriginalMeasure.mass_order
#print axioms XuGap.OriginalMeasure.residual_real
#print axioms XuGap.OriginalMeasure.residual_positive
#print axioms XuGap.OriginalMeasure.residual_at_zero

end XuGap.OriginalMeasure
