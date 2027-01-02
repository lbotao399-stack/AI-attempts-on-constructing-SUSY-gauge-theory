import ActualOldOrdinaryAliasGraphDecompose432
import ActualOldOrdinaryAliasAugmentedKernel432
/-! Restricted original actual alias compression has zero kernel
on the actual graph components, deriving graph decomposition
rather than imposing a new inverse. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryAliasRestrictedKernel432(L m:ℕ)(p:HistMomentum)
    (P:HistAlias L→Matrix (Fin 4) (Fin 4) ℂ)(H:Matrix (Fin 4) (Fin 4) ℂ)
    (X:HistAlias L→Matrix (Fin 2) (Fin 2) ℂ)(Xc Y:Matrix (Fin 2) (Fin 2) ℂ)
    (hR:∀l z,actualOldOrdinarySpinMinusRead432 (P l*ᵥ z)=
      X l*ᵥactualOldOrdinarySpinPlusRead432 (P l*ᵥ z))
    (hK:∀z,H*ᵥz=0↔actualOldOrdinarySpinPlusRead432 z=-(Y*ᵥactualOldOrdinarySpinMinusRead432 z))
    (hGraph:Xc=∑l,(actualOldOrdinaryVariableAliasT432 L m p l)^2 • X l)
    (hUnit:IsUnit (1+Xc*Y).det)
    (u:ActualOldOrdinaryFineSpin432 L→ℂ)(v:Fin 4→ℂ)
    (hu:actualOldOrdinaryCellAliasBandDiagonal432 L P*ᵥu=u)
    (hv:(1-H)*ᵥv=v)
    (h0:actualOldOrdinaryVariableAFAlias432 L m p*ᵥu+
      actualOldOrdinaryVariableAGAlias432 L m p*ᵥv=0):
    u=0 ∧ v=0:=by
  let a:=fun r:HistAlias L×Fin 2=>u (r.1,actualOldOrdinaryPlusSpin432 r.2)
  let b:=actualOldOrdinarySpinMinusRead432 v
  have ha:u=actualOldOrdinaryFineGraphJoin432 L X a:=actualOldOrdinaryAliasOccupiedDecompose432 L P X hR u hu
  have hb:v=actualOldOrdinaryCoarseEmptyJoin432 Y b:=actualOldOrdinaryAliasEmptyDecompose432 H Y hK v hv
  rw [ha,hb] at h0
  have hh:=actualOldOrdinaryAliasAugmentedKernel432 L m p X Xc Y hGraph hUnit a b h0
  rw [ha,hb,hh.1,hh.2]
  constructor
  · funext r
    rcases r with ⟨l,i⟩
    change actualOldOrdinarySpinJoin432 (fun _=>0) (X l*ᵥ(fun _=>0)) i=0
    rw [show (fun _:Fin 2=>(0:ℂ))=0 by rfl,Matrix.mulVec_zero]
    fin_cases i <;> rfl
  · funext i
    change actualOldOrdinarySpinJoin432 (-(Y*ᵥ(0:Fin 2→ℂ))) 0 i=0
    rw [Matrix.mulVec_zero,neg_zero]
    fin_cases i <;> rfl
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryAliasRestrictedKernel432
