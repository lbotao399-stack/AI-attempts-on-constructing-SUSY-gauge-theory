import ActualOldNativeSelectedLinearRareRate432
/-! Actual original finite retained selector radius rsel log(2/tc)
under the comparable lower tc band and log-square physical owner radius.
The scalar envelope is chosen before period and field values. -/
namespace Step17Source.Occupied.Marked
open Filter Topology
open scoped Topology
noncomputable section
theorem actualOldNativeRatioSelectorDelaySchedule432(c ct q Csel:ℝ)(hc:0<c)(hct:0<ct)(hq:0≤q)(hCsel:0≤Csel)
    (r tc rsel:ℝ→ℝ)(hr:∀ᶠ s:ℝ in atTop,c*s^2≤r s)
    (ht:∀ᶠ s:ℝ in atTop,ct*Real.exp (-q*s)≤tc s)
    (hsel:∀ᶠ s:ℝ in atTop,0≤rsel s∧rsel s≤Csel):
    let C:=Csel*(|Real.log (2/ct)|+q/c+1)
    ∀ᶠ s:ℝ in atTop,0<tc s∧0≤C*(1+r s)∧rsel s*Real.log (2/tc s)≤C*(1+r s):=by
  intro C
  filter_upwards [hr,ht,hsel,eventually_ge_atTop (1:ℝ)] with s hr ht hs hs1
  have hs0:0≤s:=by linarith
  have ht0:0<tc s:=(mul_pos hct (Real.exp_pos _)).trans_le ht
  have hr0:0≤r s:=(by positivity:0≤c*s^2).trans hr
  have hs2:s≤s^2:=by nlinarith [mul_nonneg hs0 (show 0≤s-1 by linarith)]
  have hcs:c*s≤r s:=(mul_le_mul_of_nonneg_left hs2 hc.le).trans hr
  have hLog:Real.log (2/tc s)≤Real.log (2/ct)+q*s:=by
    have hh:2/tc s≤2/(ct*Real.exp (-q*s)):=div_le_div_of_nonneg_left (by norm_num) (mul_pos hct (Real.exp_pos _)) ht
    have hh' := Real.log_le_log (div_pos (by norm_num) ht0) hh
    rw [div_mul_eq_div_div, Real.log_div (by positivity) (Real.exp_ne_zero _), Real.log_exp] at hh'
    linarith
  have hsB:q*s≤(q/c)*r s:=by
    have hh:=mul_le_mul_of_nonneg_left hcs (show 0≤q/c by positivity)
    rw [show q/c*(c*s)=q*s by field_simp [hc.ne']] at hh
    exact hh
  have hCap:Real.log (2/tc s)≤(|Real.log (2/ct)|+q/c+1)*(1+r s):=by
    have ha:0≤|Real.log (2/ct)|:=abs_nonneg _
    have hb:0≤q/c:=by positivity
    nlinarith only [hLog,hsB,le_abs_self (Real.log (2/ct)),hr0,ha,hb,mul_nonneg ha hr0]
  have hC:0≤C:=by unfold C;positivity
  refine ⟨ht0,by positivity,?_⟩
  exact (mul_le_mul_of_nonneg_left hCap hs.1).trans (by
    calc
      _≤Csel*((|Real.log (2/ct)|+q/c+1)*(1+r s)):=mul_le_mul_of_nonneg_right hs.2 (by positivity)
      _=_:=by unfold C;ring)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioSelectorDelaySchedule432
