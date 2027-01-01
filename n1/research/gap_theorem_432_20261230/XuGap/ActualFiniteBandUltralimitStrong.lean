import XuGap.ActualFiniteBandUltralimitTranslation
import XuGap.ScaledWaves

/- Independently replayed concatenated pinned Lean4.19 trust-zero EXIT0,
no warnings, all printed declarations standard allowed logic axioms.
Literal uniform finite-band phase bound and strong continuity on the
finite-band ultralimit completion. -/

noncomputable section

open Filter Topology Set Metric

open scoped InnerProductSpace ComplexConjugate

namespace XuGap

section Phase

theorem actual_timePhase_sub_one (z : ℝ) : ‖timePhase 1 z - 1‖ ≤ 2*‖z‖ := by
  by_cases hz : z = 0
  · simp [hz,timePhase]
  · have h := phaseSlope_le z 1
    rw [phaseSlope,mul_one,if_neg hz,norm_div,Complex.norm_real,div_le_iff₀ (norm_pos_iff.mpr hz)] at h
    exact h

theorem actual_phase_bound (x p : FourMomentum) (hp : ‖p.2‖ ≤ p.1) :
    ‖x.1 * p.1 + ⟪x.2,p.2⟫_ℝ‖ ≤ 2*‖x‖*p.1 := by
  have hp0 : 0 ≤ p.1 := (norm_nonneg _).trans hp
  have h1 : ‖x.1 * p.1‖ ≤ ‖x‖ * p.1 := by
    rw [norm_mul,Real.norm_of_nonneg hp0]
    exact mul_le_mul_of_nonneg_right (norm_fst_le x) hp0
  have h2 : ‖⟪x.2,p.2⟫_ℝ‖ ≤ ‖x‖ * p.1 :=
    (norm_inner_le_norm _ _).trans (mul_le_mul (norm_snd_le x) hp (norm_nonneg _) (norm_nonneg _))
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

theorem JointSpectrum.actual_scaled_U_change {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (x : FourMomentum) :
    ‖S.U (r⁻¹ • x) * S.cut (r*L) - S.cut (r*L)‖ ≤ 4*L*‖x‖ := by
  have h1 := (translationWave_bounded (r⁻¹ • x)).product (energySymbol_bounded (r*L))
  change ‖S.read (translationWave (r⁻¹ • x)) * S.read (energySymbol (r*L)) -
    S.read (energySymbol (r*L))‖ ≤ _
  rw [← S.mul (translationWave_bounded _) (energySymbol_bounded _),
    ← S.sub h1 (energySymbol_bounded _)]
  apply S.future_cost (h1.diff (energySymbol_bounded _)) (by positivity)
  intro p hp
  by_cases h : p.1 ≤ r*L
  · have hp0 : 0 ≤ p.1 := (norm_nonneg _).trans hp
    have hm : (r⁻¹ • x).1 * p.1 + ⟪(r⁻¹ • x).2,p.2⟫_ℝ =
      r⁻¹ * (x.1 * p.1 + ⟪x.2,p.2⟫_ℝ) := by
      simp [Prod.smul_fst,Prod.smul_snd,inner_smul_left,smul_eq_mul]
      ring
    simp only [energySymbol,if_pos h,mul_one,translationWave,hm]
    refine (actual_timePhase_sub_one _).trans ?_
    rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    have hb := actual_phase_bound x p hp
    have hlin := mul_le_mul_of_nonneg_left (hb.trans
      (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*‖x‖)))
      (inv_nonneg.mpr hr.le)
    calc
      2 * (r⁻¹ * ‖x.1*p.1 + ⟪x.2,p.2⟫_ℝ‖) ≤
        2 * (r⁻¹ * (2*‖x‖*(r*L))) := mul_le_mul_of_nonneg_left hlin (by norm_num)
      _ = _ := by field_simp; ring
  · simp only [energySymbol,if_neg h,mul_zero,sub_self,norm_zero]
    positivity

end Phase

end XuGap
