import ActualOldOrdinaryActualEndAliasPhysicalUniform432
import ActualOldOrdinaryHistoryRegularHoleCoefficient432
import ActualOldOrdinaryHistoryRegularParticleCoefficient432
import ActualOldOrdinarySmoothEndL2ByOrder432
/-! Exactly the reconstructed original physical hole E_h(d,r) or
particle E_p(d,r), each native coefficient equation. Fine
difference in the actual Fourier orientation: hole d−carry,
particle d+carry. No missing historical byte-source claim
about which signed cover the path constructor installed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1500000

def actualOldOrdinaryActualEndCoefficient432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(j:Fin 4)(particle:Bool)
    (d:LiftVector)(r:ActualOldOrdinaryFineCell432 s.L):ℂ:=
  if particle then actualPhysicalScalarComplexCoeff432
    (fun x:Momentum=>actualOldOrdinaryHistoryCellEpLiteral432 s tail (actualHistoryRealEmbed432 x) j r) d
  else actualPhysicalScalarComplexCoeff432
    (fun x:Momentum=>actualOldOrdinaryHistoryCellEhLiteral432 s tail (actualHistoryRealEmbed432 x) r j) d

def actualOldOrdinaryActualEndDisplacement432(particle:Bool)(d:LiftVector):LiftVector:=
  if particle then -d else d

def actualOldOrdinaryActualEndOrderRead432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(j:Fin 4)(particle b:Bool)(μ:Fin 4)
    (d:LiftVector)(r:ActualOldOrdinaryFineCell432 s.L):ℂ:=
  let dc:=Pi.single μ (actualOldOrdinaryFineForwardCarry432 s.L r.1 μ)
  if b then
    actualOldOrdinaryActualEndCoefficient432 s tail j particle
      (if particle then d+dc else d-dc)
      (actualOldOrdinaryFineForwardResidue432 s.L s.hL r.1 μ,r.2)-
    actualOldOrdinaryActualEndCoefficient432 s tail j particle d r
  else actualOldOrdinaryActualEndCoefficient432 s tail j particle d r

theorem actualOldOrdinaryActualEndCoefficientRealizes432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hodd:∀a∈s::tail,a.L%2=1)(j:Fin 4)(particle:Bool)
    (d:LiftVector)(r:ActualOldOrdinaryFineCell432 s.L):
    actualOldOrdinaryActualEndCoefficient432 s tail j particle d r=
      actualOldOrdinaryEndAliasPhysical432 s.L (actualOldOrdinaryActualEndAlias432 s tail j particle)
        r (actualOldOrdinaryActualEndDisplacement432 particle d):=by
  cases particle with
  | false=>exact actualOldOrdinaryHistoryRegularHoleCoefficient432 s tail hodd j r d
  | true=>exact actualOldOrdinaryHistoryRegularParticleCoefficient432 s tail hodd j r d

theorem actualOldOrdinaryActualEndOrderReadRealizes432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hodd:∀a∈s::tail,a.L%2=1)(j:Fin 4)(particle b:Bool)
    (μ:Fin 4)(d:LiftVector)(r:ActualOldOrdinaryFineCell432 s.L):
    actualOldOrdinaryActualEndOrderRead432 s tail j particle b μ d r=
      actualOldOrdinaryEndOrderRead432 s.L s.hL (actualOldOrdinaryActualEndAlias432 s tail j particle)
        b μ (actualOldOrdinaryActualEndDisplacement432 particle d) r:=by
  cases b with
  | false=>exact actualOldOrdinaryActualEndCoefficientRealizes432 s tail hodd j particle d r
  | true=>
    unfold actualOldOrdinaryActualEndOrderRead432 actualOldOrdinaryEndOrderRead432
    simp only [if_true]
    unfold actualOldOrdinaryEndAliasPhysicalDiff432
    rw [actualOldOrdinaryActualEndCoefficientRealizes432 s tail hodd j particle,
      actualOldOrdinaryActualEndCoefficientRealizes432 s tail hodd j particle]
    cases particle <;> simp [actualOldOrdinaryActualEndDisplacement432,neg_add,sub_eq_add_neg] <;> congr 1 <;> abel

theorem actualOldOrdinaryActualEndDisplacementLength432(particle:Bool)(d:LiftVector):
    actualOrdinaryEllCoverLength432 (actualOldOrdinaryActualEndDisplacement432 particle d)=
      actualOrdinaryEllCoverLength432 d:=by
  cases particle
  · rfl
  · unfold actualOldOrdinaryActualEndDisplacement432 actualOrdinaryEllCoverLength432
    simp
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryActualEndCoefficientRealizes432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryActualEndOrderReadRealizes432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryActualEndDisplacementLength432
