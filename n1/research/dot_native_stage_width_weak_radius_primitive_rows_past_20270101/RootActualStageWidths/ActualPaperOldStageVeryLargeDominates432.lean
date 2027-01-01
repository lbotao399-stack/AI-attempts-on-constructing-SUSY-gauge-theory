import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Original stage scale: s=log(gbar^{-2}), gbar=exp(-s/2),
Tlarge=gbar^{49/50}. The fixed-band upper g≤Cg*gbar gives
t=g exp((log s)^2), aF=delta*t, aN=W0*t. Both actual widths fit
the very-large threshold eventually, for any fixed nonnegative
delta,W0 after L,J,K have been chosen. No volume or row-bank choice. -/
namespace Paper
open Filter Real
open scoped Topology
noncomputable section

theorem actualPaperOldStageVeryLargeDominates432 (C ε:ℝ)(hC:0<C)(hε:0<ε):
    ∀ᶠ s:ℝ in atTop,
      C * Real.exp (-(s/2)+(Real.log s)^2) ≤
        ε * Real.exp (-(49:ℝ)/100*s) := by
  have hlog:∀ᶠ s:ℝ in atTop,(Real.log s)^2≤(1/200:ℝ)*s:=by
    filter_upwards [Real.isLittleO_pow_log_id_atTop (n:=2) |>.def (by norm_num : 0<(1/200:ℝ)),
      eventually_ge_atTop (0:ℝ)] with s hs h
    simpa [Real.norm_eq_abs,abs_of_nonneg h,abs_of_nonneg (sq_nonneg (Real.log s))] using hs
  filter_upwards [hlog,eventually_ge_atTop (200*(Real.log C-Real.log ε))] with s hl hs
  rw [← Real.exp_log hC,← Real.exp_log hε,← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

theorem actualPaperOldStageBothWidths432 (Cg δ W0:ℝ)(hCg:0<Cg)(hδ:0≤δ)(hW:0≤W0):
    ∀ᶠ s:ℝ in atTop,∀g:ℝ,0≤g→g≤Cg*Real.exp (-(s/2))→
      2*(δ*(g*Real.exp ((Real.log s)^2)))≤Real.exp (-(49:ℝ)/100*s) ∧
      2*(W0*(g*Real.exp ((Real.log s)^2)))≤Real.exp (-(49:ℝ)/100*s):=by
  let C:ℝ:=2*(δ+W0+1)*Cg
  have hC:0<C:=mul_pos (by linarith) hCg
  filter_upwards [actualPaperOldStageVeryLargeDominates432 C 1 hC one_pos] with s hs
  intro g hg hbg
  have hv:g*Real.exp ((Real.log s)^2)≤Cg*Real.exp (-(s/2)+(Real.log s)^2):=by
    rw [Real.exp_add,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hbg (Real.exp_pos _).le
  have hδC:2*δ*Cg≤C:=by
    dsimp [C]
    exact mul_le_mul_of_nonneg_right (by linarith) hCg.le
  have hWC:2*W0*Cg≤C:=by
    dsimp [C]
    exact mul_le_mul_of_nonneg_right (by linarith) hCg.le
  constructor
  · calc
      _ = (2*δ)*(g*Real.exp ((Real.log s)^2)) := by ring
      _ ≤ (2*δ)*(Cg*Real.exp (-(s/2)+(Real.log s)^2)) :=
        mul_le_mul_of_nonneg_left hv (by linarith)
      _ = (2*δ*Cg)*Real.exp (-(s/2)+(Real.log s)^2) := by ring
      _ ≤ C*Real.exp (-(s/2)+(Real.log s)^2) :=
        mul_le_mul_of_nonneg_right hδC (Real.exp_pos _).le
      _ ≤ _ := by simpa using hs
  · calc
      _ = (2*W0)*(g*Real.exp ((Real.log s)^2)) := by ring
      _ ≤ (2*W0)*(Cg*Real.exp (-(s/2)+(Real.log s)^2)) :=
        mul_le_mul_of_nonneg_left hv (by linarith)
      _ = (2*W0*Cg)*Real.exp (-(s/2)+(Real.log s)^2) := by ring
      _ ≤ C*Real.exp (-(s/2)+(Real.log s)^2) :=
        mul_le_mul_of_nonneg_right hWC (Real.exp_pos _).le
      _ ≤ _ := by simpa using hs

end
end Paper
#print axioms Paper.actualPaperOldStageVeryLargeDominates432
#print axioms Paper.actualPaperOldStageBothWidths432
