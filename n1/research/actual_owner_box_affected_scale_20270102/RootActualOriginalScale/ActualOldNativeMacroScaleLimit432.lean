import ActualOldNativeFinalMacroThreshold432
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exact original p38 localization r=O((log gbar^{-2})²) and p117
tlarge=gbar^0.98. Fixed L,J,K. The complete native weak radius
D=3 floor(floor(r/100000)/L)+4 floor(K/L)+10 satisfies (D+1)tlarge→0.
This pays the strict local analytic thresholds after fixed L,J. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Filter Topology

theorem actualOldNativeMacroRadiusUpper432 (r L K:ℕ):
    3*((r/100000)/L)+4*(K/L)+11≤r+4*(K/L)+11:=by
  have h1:(r/100000)/L≤r/100000:=Nat.div_le_self _ _
  have h2:100000*(r/100000)≤r:=Nat.mul_div_le _ _
  omega

theorem actualOldNativeMacroLogScaleLimit432:
    Tendsto (fun x:ℝ=>(Real.log x)^2*x^((49:ℝ)/50)) (𝓝[>] 0) (𝓝 0):=by
  have h:=tendsto_log_mul_rpow_nhdsGT_zero (r:=(49:ℝ)/100) (by norm_num)
  have hh:=h.pow 2
  have hh':Tendsto (fun x:ℝ=>(Real.log x*x^((49:ℝ)/100))^2) (𝓝[>] 0) (𝓝 0):=by
    simpa using hh
  apply hh'.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0:0≤x:=le_of_lt (show 0<x from hx)
  calc
    (Real.log x*x^((49:ℝ)/100))^2=(Real.log x)^2*(x^((49:ℝ)/100)*x^((49:ℝ)/100)):=by ring
    _=(Real.log x)^2*x^((49:ℝ)/50):=by rw [←Real.rpow_add (show 0<x from hx)];norm_num

theorem actualOldNativeMacroSmallnessActualScale432 (r:ℝ→ℕ)(L K:ℕ)(C:ℝ)(hC:0≤C)
    (hr:∀ᶠ x in 𝓝[>] (0:ℝ),(r x:ℝ)≤C*(Real.log x)^2):
    Tendsto (fun x:ℝ=>((3*((r x/100000)/L)+4*(K/L)+11:ℕ):ℝ)*x^((49:ℝ)/50))
      (𝓝[>] 0) (𝓝 0):=by
  have hlog:=actualOldNativeMacroLogScaleLimit432
  have hp : Tendsto (fun x:ℝ=>x^((49:ℝ)/50)) (𝓝[>] 0) (𝓝 0):=by
    have hc:=Real.continuousAt_rpow_const (0:ℝ) ((49:ℝ)/50) (Or.inr (by norm_num))
    have he:((0:ℝ)^((49:ℝ)/50))=0:=Real.zero_rpow (by norm_num)
    have hc':=hc.tendsto
    rw [he] at hc'
    exact hc'.mono_left nhdsWithin_le_nhds
  have hu:Tendsto (fun x:ℝ=>C*((Real.log x)^2*x^((49:ℝ)/50))+
      ((4*(K/L)+11:ℕ):ℝ)*x^((49:ℝ)/50)) (𝓝[>] 0) (𝓝 0):=by
    simpa using (hlog.const_mul C).add (hp.const_mul ((4*(K/L)+11:ℕ):ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have h:0≤x:=le_of_lt (show 0<x from hx)
    positivity
  · filter_upwards [self_mem_nhdsWithin,hr] with x hx hxr
    have h:0≤x:=le_of_lt (show 0<x from hx)
    have h1:((3*((r x/100000)/L)+4*(K/L)+11:ℕ):ℝ)≤(r x:ℝ)+((4*(K/L)+11:ℕ):ℝ):=by
      exact_mod_cast actualOldNativeMacroRadiusUpper432 (r x) L K
    have h2:=mul_le_mul_of_nonneg_right (h1.trans (add_le_add_left hxr _))
      (Real.rpow_nonneg h ((49:ℝ)/50))
    convert h2 using 1 <;> ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMacroRadiusUpper432
#print axioms Step17Source.Occupied.Marked.actualOldNativeMacroLogScaleLimit432
#print axioms Step17Source.Occupied.Marked.actualOldNativeMacroSmallnessActualScale432
