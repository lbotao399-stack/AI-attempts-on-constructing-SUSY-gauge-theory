import ActualFiniteNullRank432
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Actual ScheduleGeneration (2): x_q→∞,
lambda=1+loglog x_q, P=exp(lambda³), log M≥c x_q.
No arbitrary subpower premise is needed once this actual
ordinary-history scale relation is provided. -/
namespace TargetReconstruction.Rotation.ActualOriginal
open Filter
open scoped Topology
noncomputable section

theorem actualLogLogWindowTendsto (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) :
    Tendsto (fun q=>1+Real.log (Real.log (x q))) atTop atTop := by
  have h := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hx)
  simpa only [add_comm] using h.atTop_add (tendsto_const_nhds (x := (1:ℝ)))

/-- Literal original last inequality in (2). Fixed C and arbitrary
positive η. The only input is the actual ordinary-history
log M≥c x inequality already supplied by the schedule. -/
theorem actualScheduleSubpower
    (x M : ℕ → ℝ) (hx : Tendsto x atTop atTop)
    (C c η : ℝ) (hC : 0≤C) (hc : 0<c) (hη : 0<η)
    (hscale : ∀ᶠ q in atTop, 0<M q ∧ c*x q≤Real.log (M q)) :
    ∀ᶠ q in atTop, (Real.exp ((1+Real.log (Real.log (x q)))^3))^C ≤
      (M q)^η := by
  let δ : ℝ := η*c/(C+1)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hb := (Real.isLittleO_log_rpow_rpow_atTop (s:=1) (3:ℝ)
    (by norm_num)).bound hδ
  have h0 := hx.eventually hb
  have hlog := (Real.tendsto_log_atTop.comp hx).eventually_ge_atTop 1
  filter_upwards [h0,hlog,hscale,hx.eventually_gt_atTop 0] with q hq hlogq hscaleq hxq
  let λ := 1+Real.log (Real.log (x q))
  have hlogpos : 0<Real.log (x q) := zero_lt_one.trans_le hlogq
  have hλ : 0≤λ := by
    dsimp [λ]
    linarith [Real.log_nonneg hlogq]
  have hλle : λ≤Real.log (x q) := by
    dsimp [λ]
    linarith [Real.log_le_sub_one_of_pos hlogpos]
  have hpow : (Real.log (x q))^3 ≤ δ*x q := by
    simpa only [Real.rpow_natCast,Real.rpow_one,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hlogpos.le 3),abs_of_pos hxq] using hq
  have hδC : C*δ≤η*c := by
    dsimp [δ]
    rw [mul_div_assoc]
    apply (div_le_iff₀ (show 0<C+1 by positivity)).2
    nlinarith [show 0≤η*c from mul_nonneg hη.le hc.le] 
  have hλpow : λ^3 ≤ (Real.log (x q))^3 :=
    pow_le_pow_left₀ hλ hλle _
  have hcalc : λ^3*C≤η*Real.log (M q) := calc
    _ ≤ (Real.log (x q))^3*C := mul_le_mul_of_nonneg_right hλpow hC
    _ ≤ δ*x q*C := mul_le_mul_of_nonneg_right hpow hC
    _ = (C*δ)*x q := by ring
    _ ≤ (η*c)*x q := mul_le_mul_of_nonneg_right hδC hxq.le
    _ = η*(c*x q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscaleq.2 hη.le
  change (Real.exp (λ^3))^C ≤ (M q)^η
  rw [← Real.exp_mul,Real.rpow_def_of_pos hscaleq.1]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Same actual generation window with literal λ from x_q. -/
theorem actualScheduleWindowErrorTendsto
    (x R : ℕ → ℝ) (C : ℝ) (hx : Tendsto x atTop atTop)
    (hR : ∀ᶠ q in atTop,
      Real.exp ((1+Real.log (Real.log (x q)))^(7/2:ℝ)) ≤ R q) :
    Tendsto (fun q=> (Real.exp ((1+Real.log (Real.log (x q)))^3))^C *
      (R q)^(-1/2:ℝ)) atTop (𝓝 0) :=
  actualWindowErrorTendsto (fun q=>1+Real.log (Real.log (x q))) R C
    (actualLogLogWindowTendsto x hx) hR

end
end TargetReconstruction.Rotation.ActualOriginal
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualScheduleSubpower
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualScheduleWindowErrorTendsto
