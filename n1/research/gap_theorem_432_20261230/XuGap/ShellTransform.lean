import XuGap.EvenBoost
import XuGap.ShellEstimate
import XuGap.VacuumVariation

/-!
# Transport of the two estimates through scalars and graded variations
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {P : ℝ → H →L[ℂ] H} {Ω : H}
    {S a b c d : ℝ} {A B : ℝ → ℝ → H →L[ℂ] H}

theorem ShellEstimate.transport (u : ShellEstimate P Ω S a b A) {K : ℝ} (hk : 0 ≤ K)
    (hn : ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ s : ℝ, 0 < s → s ≤ S →
      ‖B E s‖ ≤ K * E^c * s^d * ‖A E s‖)
    (hv : ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ s : ℝ, 0 < s → s ≤ S →
      ‖P E (B E s Ω)‖ ≤ K * E^c * s^d * ‖P E (A E s Ω)‖) :
    ShellEstimate P Ω S (a+c) (b+d) B := by
  obtain ⟨C,hc,h⟩ := u.bound
  refine ⟨⟨K*C,mul_nonneg hk hc,fun E he hu s hs ht => ?_⟩,fun s hs ht => ?_⟩
  · refine (hn E he hu s hs ht).trans ((mul_le_mul_of_nonneg_left
      (h E he hu s hs ht) (by positivity : 0 ≤ K * E^c * s^d)).trans_eq ?_)
    rw [Real.rpow_add he,Real.rpow_add hs]
    ring
  have hz := (u.strict s hs ht).const_mul (K*s^d)
  rw [mul_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_ ?_
  · filter_upwards [small_energy] with E he
    exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg he.1.le _)
  filter_upwards [small_energy] with E he
  refine (div_le_div_of_nonneg_right (hv E he.1 he.2 s hs ht)
    (Real.rpow_nonneg he.1.le (a+c))).trans_eq ?_
  rw [Real.rpow_add he.1]
  have hp := Real.rpow_pos_of_pos he.1 c
  field_simp [hp.ne', (Real.rpow_pos_of_pos he.1 a).ne']

theorem ShellEstimate.scale (u : ShellEstimate P Ω S a b A) {K : ℝ} (hk : 0 ≤ K)
    (f : ℝ → ℝ → ℂ)
    (hf : ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ s : ℝ, 0 < s → s ≤ S → ‖f E s‖ ≤ K * E^c * s^d) :
    ShellEstimate P Ω S (a+c) (b+d) (fun E s => f E s • A E s) := by
  apply u.transport hk
  · intro E he hu s hs ht
    rw [norm_smul (f E s) (A E s)]
    exact mul_le_mul_of_nonneg_right (hf E he hu s hs ht) (norm_nonneg _)
  intro E he hu s hs ht
  rw [smul_apply,map_smul,norm_smul]
  exact mul_le_mul_of_nonneg_right (hf E he hu s hs ht) (norm_nonneg _)

theorem ShellEstimate.derivative (u : ShellEstimate P Ω S a b A) :
    ShellEstimate P Ω S (a+1) (b+1)
      (fun E s => ((↑(s*E) : ℂ)*Complex.I) • A E s) := by
  refine u.scale (K := 1) zero_le_one _ ?_
  intro E he _ s hs _
  rw [norm_mul, Complex.norm_I,Complex.norm_real, Real.norm_of_nonneg (mul_pos hs he).le,
    Real.rpow_one,Real.rpow_one]
  exact le_of_eq (by ring)

theorem vacuum_variation_parity {E : ℝ} {T Q : H →L[ℂ] H}
    (X : H →L[ℂ] H) (p : Bool) (hq : ‖Q‖ ≤ 2*√E) (hz : Q Ω = 0)
    (hc : Commute T Q) : ‖T (bandAct Q p X Ω)‖ ≤ 2*√E*‖T (X Ω)‖ := by
  cases p
  · change ‖T (rotatedAction Q false X Ω)‖ ≤ _
    rw [rotatedAction,LinearMap.smul_apply,gradedAction_even,smul_apply,
      sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
      hz,map_zero,sub_zero,map_smul,norm_smul,descentPhase_norm,one_mul,
      ← mul_apply_eq_comp,hc.eq,mul_apply_eq_comp]
    exact Q.le_of_opNorm_le hq _
  exact vacuum_variation X hq hz hc

theorem ShellEstimate.variation (u : ShellEstimate P Ω S a b A)
    (Q : ℝ → H →L[ℂ] H) (p : Bool)
    (hq : ∀ E : ℝ, 0 < E → E ≤ 1 →
      ‖Q E‖ ≤ 2*√E ∧ Q E Ω = 0 ∧ Commute (P E) (Q E)) :
    ShellEstimate P Ω S (a+1/2) b (fun E s => bandAct (Q E) p (A E s)) := by
  rw [← add_zero b]
  apply u.transport (K := 4) (by norm_num)
  · intro E he hu s _ _
    rw [Real.rpow_zero,mul_one,← Real.sqrt_eq_rpow]
    exact bandAct_bound (hq E he hu).1 p le_rfl
  intro E he hu s _ _
  obtain ⟨hn,hz,hc⟩ := hq E he hu
  rw [Real.rpow_zero,mul_one,← Real.sqrt_eq_rpow]
  refine (vacuum_variation_parity _ _ hn hz hc).trans ?_
  gcongr
  norm_num

end XuGap
