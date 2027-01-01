import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp
/-! Fixed-stage original linear ratio scale. Gaussian sqrt(y) is
paid by the genuine quadratic-log reserve in physical r. This
uses an explicit schedule bound y≤Cy exp(qv) and r≥c v², no
assumption that y or the coupling is constant. -/
namespace Step17Source.Occupied.Marked
open Filter Topology
open scoped Topology
noncomputable section
theorem actualOldNativeRatioGaussianLogReserve432
    (q c C:ℝ)(hc:0<c)(hC:0≤C):
    Tendsto (fun v:ℝ=>C*Real.exp (q*v-c*v^2)) atTop (𝓝 0):=by
  have hneg:Tendsto (fun v:ℝ=>-v) atTop atBot:=tendsto_neg_atTop_atBot
  have h0:Tendsto (fun v:ℝ=>C*Real.exp (-v)) atTop (𝓝 0):=by
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul C
  apply squeeze_zero' _ _ h0
  · exact Eventually.of_forall (fun v=>mul_nonneg hC (Real.exp_nonneg _))
  · filter_upwards [eventually_ge_atTop (max 0 ((q+1)/c))] with v hv
    have hv0:0≤v:=(le_max_left _ _).trans hv
    have hq0:q+1≤v*c:=(div_le_iff₀ hc).mp ((le_max_right _ _).trans hv)
    have hq:(q+1)≤c*v:=by simpa [mul_comm] using hq0
    have hqv:((q+1):ℝ)*v≤c*v^2:=by nlinarith [mul_le_mul_of_nonneg_right hq hv0]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC
theorem actualOldNativeRatioLinearPriceScale432
    (r y:ℝ→ℝ)(σ c q Cy C:ℝ)(hσ:0<σ)(hc:0<c)(hq:0≤q)(hCy:0≤Cy)(hC:0≤C)
    (hr:∀ᶠ v:ℝ in atTop,c*v^2≤r v)
    (hy:∀ᶠ v:ℝ in atTop,0≤y v∧y v≤Cy*Real.exp (q*v)):
    Tendsto (fun v:ℝ=>Real.sqrt (Real.sqrt (y v)*C*Real.exp (-σ*r v))) atTop (𝓝 0):=by
  have hlim:Tendsto (fun v:ℝ=>(Cy+1)*C*Real.exp (q*v-(σ*c)*v^2)) atTop (𝓝 0):=
    actualOldNativeRatioGaussianLogReserve432 q (σ*c) ((Cy+1)*C) (mul_pos hσ hc) (by positivity)
  have hinner:Tendsto (fun v:ℝ=>Real.sqrt (y v)*C*Real.exp (-σ*r v)) atTop (𝓝 0):=by
    apply squeeze_zero' _ _ hlim
    · exact Eventually.of_forall (fun v=>by positivity)
    · filter_upwards [hr,hy,eventually_ge_atTop (0:ℝ)] with v hrv hyv hv
      have hs:Real.sqrt (y v)≤y v+1:=by
        nlinarith [Real.sq_sqrt hyv.1, sq_nonneg (Real.sqrt (y v)-1)]
      have hExp:1≤Real.exp (q*v):=Real.one_le_exp (mul_nonneg hq hv)
      have hyb:y v+1≤(Cy+1)*Real.exp (q*v):=by nlinarith [hyv.2,hExp]
      have hdec:Real.exp (-σ*r v)≤Real.exp (-(σ*c)*v^2):=
        Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hrv hσ.le])
      calc
        _≤((Cy+1)*Real.exp (q*v))*C*Real.exp (-(σ*c)*v^2):=by
          gcongr
          exact hs.trans hyb
        _=_:=by rw [sub_eq_add_neg,Real.exp_add];ring
  simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp hinner)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioGaussianLogReserve432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioLinearPriceScale432
