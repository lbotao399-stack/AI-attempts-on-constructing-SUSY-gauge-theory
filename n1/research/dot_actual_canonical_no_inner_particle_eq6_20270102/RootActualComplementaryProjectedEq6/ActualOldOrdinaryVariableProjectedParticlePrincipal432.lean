import ActualOldOrdinaryVariableProjectedEndPrincipal432
import ActualOldOrdinaryPaperBandProjectionLaws432
import ActualOldOrdinaryVariableProjectionGraphRange432
/-! Exact original complementary projected Eq6 for dual
particle end. Same true C=1-H and Y_c=Σ t_l²Y_l.
Use C_+ = −Y_c C_−, so principal Y_l C_- regularized by
−C_+ minus true nonprincipal sum. No principal pole inversion. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex Step17Source.Occupied.Marked
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryVariableComplementGraphColumn432(steps:List ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hD:actualOldOrdinarySpinPrincipalDLiteral432 steps p≠0)
    (hH:actualOldOrdinaryVariableSpinHden432 steps p≠0)(j:Fin 4):
    let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 steps p
    let C:=1-H
    let Y:=actualOldOrdinaryPaperGraphY432 (fun i=>
      actualOldOrdinarySpinGraphAlias432 steps (actualOldOrdinaryBandKernelLiteral432 i) p)
    Y *ᵥ (fun k=>C (actualOldOrdinaryMinusSpin432 k) j)=
      -(fun k=>C (actualOldOrdinaryPlusSpin432 k) j):=by
  let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 steps p
  let C:=1-H
  let v:=fun i=>actualOldOrdinarySpinGraphAlias432 steps (actualOldOrdinaryBandKernelLiteral432 i) p
  let f:=actualOldOrdinarySpinPrincipalDLiteral432 steps p/actualOldOrdinaryVariableSpinHden432 steps p
  let z:Fin 4→ℂ:=fun k=>C k j
  have hp:=actualOldOrdinaryVariableBandGraphParameters432 steps p hD hH
  have hpH:H=actualOldOrdinaryPaperBandProjection432 f (fun i=>f*v i):=hp.1
  have hi:H*H=H:=by rw [hpH];exact actualOldOrdinaryPaperBandProjectionIdempotent432 f v hp.2
  have hc:H*C=0:=by dsimp only [C];rw [Matrix.mul_sub,Matrix.mul_one,hi,sub_self]
  have hz:H*ᵥ z=0:=by
    funext k
    have h:=congrFun (congrFun hc k) j
    exact h
  have hh:=(actualOldOrdinaryVariableProjectionGraphRange432 steps p hD hH z).2.mp hz
  change actualOldOrdinaryPaperGraphY432 v *ᵥ (fun k=>C (actualOldOrdinaryMinusSpin432 k) j)=
    -(fun k=>C (actualOldOrdinaryPlusSpin432 k) j)
  change (fun k=>C (actualOldOrdinaryPlusSpin432 k) j)=
    -(actualOldOrdinaryPaperGraphY432 v *ᵥ (fun k=>C (actualOldOrdinaryMinusSpin432 k) j)) at hh
  rw [hh,neg_neg]

theorem actualOldOrdinaryVariableProjectedParticlePrincipal432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hL:s.L%2=1)(hM:actualOldOrdinarySpinWidthLiteral432 tail%2=1)
    (p:HistMomentum)
    (hD:actualOldOrdinarySpinPrincipalDLiteral432 (s::tail) p≠0)
    (hH:actualOldOrdinaryVariableSpinHden432 (s::tail) p≠0)(j:Fin 4)(i:Fin 2)
    (a:HistAlias s.L)(ha:actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p a≠0):
    let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
    let C:=1-H
    let Y:=fun l=>actualOldOrdinaryPaperGraphY432 (fun i=>
      actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 i) (histAliasMomentum s.L p l))
    let t:=actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p
    (Y a *ᵥ (fun k=>C (actualOldOrdinaryMinusSpin432 k) j)) i=
      (t a^2)⁻¹*(-C (actualOldOrdinaryPlusSpin432 i) j-
        ∑l∈Finset.univ.erase a,t l^2*(Y l *ᵥ (fun k=>C (actualOldOrdinaryMinusSpin432 k) j)) i):=by
  let C:=1-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
  let Y:=fun l=>actualOldOrdinaryPaperGraphY432 (fun i=>
      actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 i) (histAliasMomentum s.L p l))
  let Yc:=actualOldOrdinaryPaperGraphY432 (fun i=>
      actualOldOrdinarySpinGraphAlias432 (s::tail) (actualOldOrdinaryBandKernelLiteral432 i) p)
  let t:=actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p
  let z:=fun k=>C (actualOldOrdinaryMinusSpin432 k) j
  have hh:=actualOldOrdinaryProjectedGraphSum432 t Y Yc (actualOldOrdinaryVariableGraphTransfer432 s tail hL hM p).2 z i
  have hc:=congrFun (actualOldOrdinaryVariableComplementGraphColumn432 (s::tail) p hD hH j) i
  change (Yc*ᵥz) i=-C (actualOldOrdinaryPlusSpin432 i) j at hc
  rw [hc,←Finset.sum_erase_add _ _ (Finset.mem_univ a)] at hh
  have he:t a^2*(Y a*ᵥ z) i=-C (actualOldOrdinaryPlusSpin432 i) j-
      ∑l∈Finset.univ.erase a,t l^2*(Y l*ᵥ z) i:=by linear_combination hh
  change (Y a*ᵥz) i=_
  rw [←he]
  field_simp [ha] <;> rfl
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryVariableComplementGraphColumn432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryVariableProjectedParticlePrincipal432
