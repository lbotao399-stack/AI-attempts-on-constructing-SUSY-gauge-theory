import ActualOldNativeLiteralStationaryT0JointAdmission432
import ActualOldNativeLiteralStationaryRadiusCurve432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Filter Topology
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
/-- Exact original chosen before-period R,Cd, at the same stationary curve
and literal actual scalar equality, including both support thresholds. -/
noncomputable abbrev actualOldNativeLiteralStationaryT0JointAt432 :=
  fun (step:ActualOrdinaryHistoryStep)(bf bc Rsel δF δQ δ Wth cchart cfrozen dchart:ℝ)
    (hF:0<δF)(hQ:0<δQ)(hd:0<dchart) =>
  let hJ:=actualOldNativeLiteralStationaryT0JointAdmission432 step bf bc Rsel δF δQ δ Wth cchart cfrozen dchart hF hQ hd
  let R0:=Classical.choose hJ
  let hJ0:=Classical.choose_spec hJ
  let R:=Classical.choose hJ0
  let hJR:=Classical.choose_spec hJ0
  let Cd:=Classical.choose hJR
  let hJC:=Classical.choose_spec hJR
  let ell:=11*Real.log (step.L:ℝ)/(3*Real.pi^2)
  let vv:=fun s:ℝ=>actualOldNativeLiteralStationaryRows432 step.L bf bc Rsel (Real.exp s-ell)
  let rr:=fun s:ℝ=>actualOldNativeLiteralStationaryRadius432 (Real.exp s-ell)
  let Rstrong:=max (200+12*((step.J+3:ℕ):ℝ)) (max R0 (Classical.choose (actualOldNativeLiteralT0StageSupportBudget432 step)))
  have hL:1≤step.L:=step.hL
  let hRad:=actualOldNativeLiteralStationaryRadiusCurve432 step.L hL
  have hS:=hRad.2.eventually (eventually_ge_atTop Rstrong)
  let hEvent:=hJC.2.2.2.2.2.and hS
  fun (s:ℝ)(v:ActualPhysicalRowScalars)(r:ℝ)(hVEq:v=vv s)(hrEq:r=rr s)
    (hCutoff:Classical.choose (Filter.eventually_atTop.1 hEvent)≤s) =>
    let P:=actualOldNativeT0Radius432 step.L step.J
    let p:=2*P+1
    let Kroute:=step.L+8*P
    let Dn:=2*(Kroute/step.L)+4
    let W0:=2*cchart+cfrozen
    have hAt: (0≤v.tc ∧ v.tc≤2*v.t ∧ v.tc≤1 ∧
        96*(p:ℝ)^10*(2*(δ*v.t))<δF ∧
        3*(Kroute:ℝ)*(6*v.t*(2*((2*step.L+2*Kroute+2:ℕ):ℝ)+2))<1 ∧
        3*(Kroute:ℝ)*(6*v.t*(2*((2*step.L+2*Kroute+2:ℕ):ℝ)+2))<δF ∧
        actualOldNativeRelativeCopyConstant432 step.L Kroute (2*Wth)*v.t<dchart ∧
        6*v.tc*(2*(Dn:ℝ)+2)≤R ∧
        25*(Kroute:ℝ)*(6*v.tc*(2*(Dn:ℝ)+2)+4*W0*v.t)<1 ∧
        3*(Kroute:ℝ)*(6*v.tc*(2*(Dn:ℝ)+2)+4*W0*v.t)<δF ∧
        (25*(Kroute:ℝ)*(6*v.tc*(2*(Dn:ℝ)+2)+4*W0*v.t))^2/2<δQ ∧
        6*W0*v.t≤1) ∧ Rstrong≤r := by
      have hh:=(Classical.choose_spec (Filter.eventually_atTop.1 hEvent)) s hCutoff
      have hv2:actualOldNativeLiteralStationaryRows432 step.L bf bc Rsel (Real.exp s-11*Real.log (step.L:ℝ)/(3*Real.pi^2))=v:=hVEq.symm
      have hr2:actualOldNativeLiteralStationaryRadius432 (Real.exp s-11*Real.log (step.L:ℝ)/(3*Real.pi^2))=r:=hrEq.symm
      dsimp only at hh
      simp only [hv2,hr2] at hh
      exact hh
    have hStrong:200+12*((step.J+3:ℕ):ℝ)≤r:=(le_max_left _ _).trans hAt.2
    have hSupport:Classical.choose (actualOldNativeLiteralT0StageSupportBudget432 step)≤r:=
      (le_max_right _ _).trans ((le_max_right _ _).trans hAt.2)
    And.intro hJC.2.2.1 (And.intro hJC.2.2.2.1 (And.intro hAt.1
      (And.intro hStrong hSupport)))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralStationaryT0JointAt432
