import Mathlib

/-! Functional Eq.(1): one original A microscopic partition function,
two exact integration schedules and P compensators on smaller physical
volume. No new P pressure, and no independently fit constants. -/
namespace XuGap
noncomputable section

theorem originalACompensatedLog944 (Z u C V:ℝ)
    (hZ:0<Z) (hlo:Real.exp (-C*V)≤Real.exp (-u)*Z)
    (hhi:Real.exp (-u)*Z≤Real.exp (C*V)):
    |Real.log Z-u|≤C*V:=by
  have hp:0<Real.exp (-u)*Z:=mul_pos (Real.exp_pos _) hZ
  have hl:=Real.log_le_log (Real.exp_pos _) hlo
  rw [Real.log_exp,Real.log_mul (Real.exp_ne_zero _) hZ.ne',Real.log_exp] at hl
  have hh:=Real.log_le_log hp hhi
  rw [Real.log_exp,Real.log_mul (Real.exp_ne_zero _) hZ.ne',Real.log_exp] at hh
  apply abs_le.mpr
  constructor <;> linarith

theorem originalPCommonScalar944 (ZA u₁ u₂ C VA₁ VA₂ η:ℝ)
    (hZ:0<ZA) (hη:0≤η)
    (hlo₁:Real.exp (-C*VA₁)≤Real.exp (-u₁)*ZA)
    (hhi₁:Real.exp (-u₁)*ZA≤Real.exp (C*VA₁))
    (hlo₂:Real.exp (-C*VA₂)≤Real.exp (-u₂)*ZA)
    (hhi₂:Real.exp (-u₂)*ZA≤Real.exp (C*VA₂)):
    |η*u₁-η*u₂|≤C*(η*VA₁+η*VA₂):=by
  have h₁:=originalACompensatedLog944 ZA u₁ C VA₁ hZ hlo₁ hhi₁
  have h₂:=originalACompensatedLog944 ZA u₂ C VA₂ hZ hlo₂ hhi₂
  have hh:|u₁-u₂|≤C*VA₁+C*VA₂:=by
    rw [show u₁-u₂=(Real.log ZA-u₂)-(Real.log ZA-u₁) by ring]
    exact (abs_sub _ _).trans (by linarith)
  rw [←mul_sub,abs_mul,abs_of_nonneg hη]
  have he:=mul_le_mul_of_nonneg_left hh hη
  convert he using 1;ring

theorem originalPCompensatedChange944 (Z u₁ u₂ B L U:ℝ)
    (hZ:0≤Z) (hL:0<L)
    (h:|u₁-u₂|≤B)
    (hlo:L≤Real.exp (-u₁)*Z)
    (hhi:Real.exp (-u₁)*Z≤U):
    Real.exp (-B)*L≤Real.exp (-u₂)*Z ∧
      Real.exp (-u₂)*Z≤Real.exp B*U:=by
  have h₀:=abs_le.mp h
  have hpos:0≤Real.exp (-u₁)*Z:=mul_nonneg (Real.exp_nonneg _) hZ
  have hl:Real.exp (-B)≤Real.exp (u₁-u₂):=Real.exp_le_exp.mpr h₀.1
  have hu:Real.exp (u₁-u₂)≤Real.exp B:=Real.exp_le_exp.mpr h₀.2
  have eq:Real.exp (-u₂)*Z=Real.exp (u₁-u₂)*(Real.exp (-u₁)*Z):=by
    rw [←mul_assoc,←Real.exp_add]
    congr 2
    ring
  rw [eq]
  constructor
  · exact mul_le_mul hl hlo hL.le (Real.exp_nonneg _)
  · exact mul_le_mul hu hhi hpos (Real.exp_nonneg _)

#print axioms originalACompensatedLog944
#print axioms originalPCommonScalar944
#print axioms originalPCompensatedChange944
end
end XuGap
