import ActualOldNativeLiteralStationaryWidths432
import Mathlib.Analysis.SpecialFunctions.Exp
namespace Step17Source.Occupied.Marked
open Filter Topology
open Step17Source.Occupied.HardTwo
noncomputable section
set_option maxHeartbeats 1000000

/-- The original stationary schedule in the actual scalar parameter
s=log y. Invert it exactly as x=exp s−ell. Thus the same v.t,v.tc
satisfy the existing fixed-before-period Taylor admission envelope
with Ct=1, and the two-sided physical adjacent-width comparison.
There is no independent function t or tc to fit. -/
theorem actualOldNativeLiteralStationaryStageEnvelope432(L:ℕ)(hL:1≤L)(bf bc Rsel:ℝ):
    let ell:=11*Real.log (L:ℝ)/(3*Real.pi^2)
    let v:=fun s:ℝ=>actualOldNativeLiteralStationaryRows432 L bf bc Rsel (Real.exp s-ell)
    ∀ᶠ s in atTop,
      let x:=Real.exp s-ell
      0<x∧(v s).t=Real.exp (-s/2)*Real.exp ((Real.log s)^2)∧
      0<(v s).t∧0<(v s).tc∧(v s).tc≤2*(v s).t∧(1/2:ℝ)≤(v s).tc/(v s).t:=by
  intro ell v
  obtain ⟨X0,hX⟩:=actualOldNativeLiteralStationaryWidthsComparable432 L hL
  have he:∀ᶠ s:ℝ in atTop,max X0 1+ell≤Real.exp s:=by
    let A:=max (max X0 1+ell) 1
    have hA:0<A:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    filter_upwards [eventually_ge_atTop (Real.log A)] with s hs
    have ha : A ≤ Real.exp s := by simpa only [Real.exp_log hA] using Real.exp_le_exp.mpr hs
    exact (show max X0 1+ell≤A from le_max_left _ _).trans ha
  filter_upwards [he] with s hs
  let x:=Real.exp s-ell
  have hx:X0≤x:=by unfold x;linarith [le_max_left X0 (1:ℝ)]
  have hx0:0<x:=by unfold x;linarith [le_max_right X0 (1:ℝ)]
  have hr:=hX x hx
  have hy:x+ell=Real.exp s:=by unfold x;ring
  have hExact:(v s).t=Real.exp (-s/2)*Real.exp ((Real.log s)^2):=by
    change actualOldNativeLiteralStationaryWidth432 (x+ell)=_
    rw [hy,actualOldNativeLiteralStationaryWidthEnvelope432 _ (Real.exp_pos _),Real.log_exp]
  exact ⟨hx0,hExact,hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralStationaryStageEnvelope432
