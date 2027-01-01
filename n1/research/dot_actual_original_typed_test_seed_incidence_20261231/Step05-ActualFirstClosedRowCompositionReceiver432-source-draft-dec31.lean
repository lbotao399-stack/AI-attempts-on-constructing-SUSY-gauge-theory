import ActualFirstCompoundPositiveRowsSymbol432
import Step05ActualFirstHardCurlFactorReceiver432
import Mathlib.Tactic

/-! Actual first closed-curvature row composition. Inputs are the
specific original hard root Gram/metric-chain and soft dual T
receipts, not an assumed arbitrary M bound. These implications
separate exact source algebra from physical/native registration. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix

theorem actualFirstHardClosedM432 (c:ActualHardRowConstants)(p:HistMomentum)
    (hGram:(actualHardJ c (-p))ᵀ*actualHardJ c p*histD1 p=
      actualRegularHsymbol actualHardTwoPoleSplit p*histD1 p)
    (hInv:(actualRegularHsymbol actualHardTwoPoleSplit p)⁻¹*
      actualRegularHsymbol actualHardTwoPoleSplit p=1)
    (hL:actualHardLprime p*histD1 p=hardFineD1 p*actualHardA0tree p)
    (hClosed:actualHardFineHinv c p*(hardFineD1 p*actualHardA0tree p)=
      hardFineD1 p*actualHardA0tree p):
    actualHardM c p*(actualHardJ c p*histD1 p)=
      actualHardFineJ c p*(hardFineD1 p*actualHardA0tree p):=by
  unfold actualHardM actualHardT
  calc
    _=actualHardFineJ c p*(actualHardFineHinv c p*
      (actualHardLprime p*((actualRegularHsymbol actualHardTwoPoleSplit p)⁻¹*
        ((actualHardJ c (-p))ᵀ*actualHardJ c p*histD1 p)))):=by
      simp only [mul_assoc]
    _=_:=by
      rw [hGram,←mul_assoc,hInv,one_mul,hL,hClosed]

/-- Original soft on-closed coefficient from exact actual T identity
and modified metric receipts. Same actual hard output J is soft input
J, not a replacement bare metric. -/
theorem actualFirstSoftClosedMf432 (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)
    (hGram:actualComplexSymbolDual
      (actualJSymbol (actualOrdinaryPoleStep actualHardTwoPoleSplit step)
        s.σout s.cdout s.outRoot) p*
       actualJSymbol (actualOrdinaryPoleStep actualHardTwoPoleSplit step)
        s.σout s.cdout s.outRoot p*histD1 p=
      actualRegularHsymbol (actualOrdinaryPoleStep actualHardTwoPoleSplit step) p*histD1 p)
    (hT:actualRegularTAlias actualHardTwoPoleSplit step p l*
       (actualRegularHsymbol (actualOrdinaryPoleStep actualHardTwoPoleSplit step) p*histD1 p)=
       actualRegularHsymbol actualHardTwoPoleSplit (histAliasMomentum step.L p l)*
       (histD1 (histAliasMomentum step.L p l)*actualRegularA0Alias actualHardTwoPoleSplit step p l))
    (hInv:actualModifiedHinv actualHardTwoPoleSplit h.σhard (histAliasMomentum step.L p l)*
      (actualRegularHsymbol actualHardTwoPoleSplit (histAliasMomentum step.L p l)*
       (histD1 (histAliasMomentum step.L p l)*actualRegularA0Alias actualHardTwoPoleSplit step p l))=
      histD1 (histAliasMomentum step.L p l)*actualRegularA0Alias actualHardTwoPoleSplit step p l):
    actualOrdinaryMf actualHardTwoPoleSplit step (actualFirstSoftRowConstants h s) p l*
      (actualJSymbol (actualOrdinaryPoleStep actualHardTwoPoleSplit step)
        s.σout s.cdout s.outRoot p*histD1 p)=
      actualHardJ h (histAliasMomentum step.L p l)*
        (histD1 (histAliasMomentum step.L p l)*actualRegularA0Alias actualHardTwoPoleSplit step p l):=by
  let k:=histAliasMomentum step.L p l
  let Jc:=actualJSymbol (actualOrdinaryPoleStep actualHardTwoPoleSplit step)
    s.σout s.cdout s.outRoot
  unfold actualOrdinaryMf actualFirstSoftRowConstants
  dsimp
  calc
    _=actualHardJ h k*(actualModifiedHinv actualHardTwoPoleSplit h.σhard k*
      (actualRegularTAlias actualHardTwoPoleSplit step p l*
        (actualComplexSymbolDual Jc p*Jc p*histD1 p))):=by
      unfold actualHardJ
      simp [Jc,k,mul_assoc]
    _=_:=by rw [hGram,hT,hInv]

/-- Exact actual composed raw fine column from the two closed-row
identities above at one actual soft alias. Native physical residue
sum and rooted coordinate identification separate. -/
theorem actualFirstCompositeClosedMf432 (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)
    (hHard:let k:=histAliasMomentum step.L p l
      actualHardM h k*(actualHardJ h k*histD1 k)=
        actualHardFineJ h k*(hardFineD1 k*actualHardA0tree k))
    (hSoft:actualOrdinaryMf actualHardTwoPoleSplit step (actualFirstSoftRowConstants h s) p l*
      (actualJSymbol (actualOrdinaryPoleStep actualHardTwoPoleSplit step)
        s.σout s.cdout s.outRoot p*histD1 p)=
      actualHardJ h (histAliasMomentum step.L p l)*
        (histD1 (histAliasMomentum step.L p l)*actualRegularA0Alias actualHardTwoPoleSplit step p l)):
    let k:=histAliasMomentum step.L p l
    actualFirstMfAlias h s step p l*
      (actualJSymbol (actualOrdinaryPoleStep actualHardTwoPoleSplit step)
        s.σout s.cdout s.outRoot p*histD1 p)=
      actualHardFineJ h k*
        (hardFineD1 k*(actualHardA0tree k*actualRegularA0Alias actualHardTwoPoleSplit step p l)):=by
  dsimp [actualFirstMfAlias] at hHard ⊢
  rw [mul_assoc,hSoft]
  simp only [←mul_assoc]
  rw [hHard]
  simp [mul_assoc]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstCompositeClosedMf432
