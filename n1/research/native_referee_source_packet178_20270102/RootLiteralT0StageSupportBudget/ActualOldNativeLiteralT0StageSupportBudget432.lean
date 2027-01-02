import ActualOldNativeCanonicalRowSupportRadius432
import ActualOldNativeLiteralCenteredT0432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Filter Topology
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000

/-- Explicit common local read ball, for both physical fine and noise
Taylor clients. The fixed threshold depends only on the actual stage
L,J. A genuine historical cut fitting inside r, and r above the
threshold, pay the two cardinal/route budgets without a fitted B. -/
theorem actualOldNativeLiteralT0StageSupportBudget432(step:ActualOrdinaryHistoryStep):
    let P:=actualOldNativeT0Radius432 step.L step.J
    let Kroute:=step.L+8*P
    let Dn:=2*(Kroute/step.L)+4
    ∃R0:ℝ,0≤R0∧∀(r:ℝ)(cut:ℕ),R0≤r→(cut:ℝ)/(step.L:ℝ)≤r→
      ∃B:ℝ,0≤B∧actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P≤B∧
        (((cut+5)/step.L+1:ℕ):ℝ)≤B∧(Dn:ℝ)≤B∧
        B+(((2*step.L+2*Kroute+2+2)/step.L+1:ℕ):ℝ)≤2*r∧
        ((Dn+2:ℕ):ℝ)≤2*r∧(cut:ℝ)/(step.L:ℝ)+1≤2*r:=by
  intro P Kroute Dn
  let A:ℝ:=4/(step.L:ℝ)+3+(((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)+2)+
      (5/(step.L:ℝ)+1)+(Dn:ℝ)
  let D:ℝ:=(((2*step.L+2*Kroute+2+2)/step.L+1:ℕ):ℝ)
  let R0:ℝ:=A+D+(Dn:ℝ)+3
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hA:0≤A:=by unfold A;positivity
  have hD:0≤D:=by unfold D;positivity
  have hR:0≤R0:=by unfold R0;positivity
  refine ⟨R0,hR,?_⟩
  intro r cut hr hcut
  let B:=r+A
  have hr0:0≤r:=hR.trans hr
  have h4:((cut+4:ℕ):ℝ)/(step.L:ℝ)+3≤B:=by
    push_cast
    rw [add_div]
    unfold B A
    linarith [show 0≤(((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)+2) by positivity,
      show 0≤5/(step.L:ℝ)+1 by positivity, show 0≤(Dn:ℝ) by positivity]
  have hnoise:((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)+2≤B:=by
    unfold B A
    linarith [show 0≤4/(step.L:ℝ)+3 by positivity,show 0≤5/(step.L:ℝ)+1 by positivity,
      show 0≤(Dn:ℝ) by positivity]
  have hread:(((cut+5)/step.L+1:ℕ):ℝ)≤B:=by
    have hdiv:(((cut+5)/step.L:ℕ):ℝ)≤((cut+5:ℕ):ℝ)/(step.L:ℝ):=Nat.cast_div_le
    push_cast at hdiv ⊢
    rw [add_div] at hdiv
    unfold B A
    linarith [show 0≤4/(step.L:ℝ)+3 by positivity,
      show 0≤(((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)+2) by positivity,show 0≤(Dn:ℝ) by positivity]
  have hDn:(Dn:ℝ)≤B:=by
    unfold B A
    linarith [show 0≤4/(step.L:ℝ)+3 by positivity,
      show 0≤(((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)+2) by positivity,
      show 0≤5/(step.L:ℝ)+1 by positivity]
  have hBD:B+D≤2*r:=by unfold B R0 at *;linarith [show 0≤(Dn:ℝ) by positivity]
  have hDn2:((Dn+2:ℕ):ℝ)≤2*r:=by push_cast;unfold R0 at hr;linarith
  have hreach:(cut:ℝ)/(step.L:ℝ)+1≤2*r:=by unfold R0 at hr;linarith [show 0≤(Dn:ℝ) by positivity]
  exact ⟨B,by unfold B;positivity,by unfold actualOldNativeCanonicalRowSupportRadius432;exact max_le h4 hnoise,
    hread,hDn,hBD,hDn2,hreach⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0StageSupportBudget432
