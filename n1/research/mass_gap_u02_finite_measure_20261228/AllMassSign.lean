import XuGap.MassReflection
import XuGap.AxialSource

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Exact reflection, with a single factor for every source degree
-/

attribute [local instance] slot_nonzero
variable (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig)
variable (ha : gaugeDensity r.beta U ≠ 0)
include ha

theorem mass_change : ∃ T : Op r.geometry.n, T^4 = 1 ∧
    T.det = Complex.I ^ modeCount r U ∧
    ∀ m : ℝ, Tᵀ * majoranaMatrix U m * T = majoranaMatrix U (-m) := by
  obtain ⟨S,P,o⟩ := odd_plane (actual_axial U r.beta ha) _ (herm_pair U r.beta ha)
  refine ⟨completedSign S P Complex.I,o.four,?_,o.reverse_mass r.beta ha⟩
  have h : P.trace = (modeCount r U:ℂ) := by rw [o.kernel.trace,count_herm r U]
  rw [← o.mul_phase,Matrix.det_mul,o.orientation r.beta ha r.geometry.even,one_mul]
  exact o.kernel.determinant (actual_axial U r.beta ha).herm h _ Complex.I_ne_zero

theorem mass_change_source : ∃ T : Op r.geometry.n, T^4 = 1 ∧
    ∀ (m : ℝ) (k : ℕ) (f : Fin k → r.slots → ℂ),
      fieldWord U (-m) k (fun j => f j ᵥ* T) =
        fieldWord U m k f * Complex.I ^ modeCount r U := by
  obtain ⟨T,h,d,e⟩ := mass_change r U ha
  refine ⟨T,h,fun m k f => ?_⟩
  have t := source_congruence _ T (skew_majorana r.beta U m ha) f
  rw [e,d] at t
  exact t

theorem mass_change_vacuum (m : ℝ) :
    vacuum U (-m) = vacuum U m * Complex.I ^ modeCount r U := by
  obtain ⟨T,_,d,e⟩ := mass_change r U ha
  have t := vacuum_congruence _ T (skew_majorana r.beta U m ha)
  rw [e,d] at t
  exact t

theorem all_mass_sign {j : ℕ} (h : modeCount r U = 2*j) (m : ℝ) :
    vacuum U (-m) = vacuum U m * (-1:ℂ)^j := by
  rw [mass_change_vacuum r U ha,h,pow_mul,Complex.I_sq]

theorem residual_even {P : Op r.geometry.n} (p : ZeroProjection (hermD U) P)
    {j : ℕ} (h : modeCount r U = 2*j) (m : ℝ) :
    residual U P (-m) = residual U P m := by
  by_cases b : m = 0
  · rw [b,neg_zero]
  have t := all_mass_sign r U ha h m
  rw [mass_order r U ha p h] at t
  dsimp only at t
  rw [Complex.ofReal_neg,neg_eq_neg_one_mul,mul_pow,mul_comm _ ((-1:ℂ)^j),
    ← mul_assoc] at t
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j (by norm_num))
    (pow_ne_zero j (Complex.ofReal_ne_zero.mpr b))) t

theorem residual_all_positive {P : Op r.geometry.n} (p : ZeroProjection (hermD U) P)
    {j : ℕ} (h : modeCount r U = 2*j) (m : ℝ) :
    0 < (residual U P m).re := by
  rcases lt_trichotomy m 0 with hm|hm|hm
  · rw [← residual_even r U ha p h]
    exact residual_positive r U ha p h _ (neg_pos.mpr hm)
  · rw [hm]
    exact residual_at_zero r U ha p h
  · exact residual_positive r U ha p h _ hm

#print axioms XuGap.OriginalMeasure.mass_change
#print axioms XuGap.OriginalMeasure.mass_change_source
#print axioms XuGap.OriginalMeasure.mass_change_vacuum
#print axioms XuGap.OriginalMeasure.all_mass_sign
#print axioms XuGap.OriginalMeasure.residual_even
#print axioms XuGap.OriginalMeasure.residual_all_positive

end XuGap.OriginalMeasure
