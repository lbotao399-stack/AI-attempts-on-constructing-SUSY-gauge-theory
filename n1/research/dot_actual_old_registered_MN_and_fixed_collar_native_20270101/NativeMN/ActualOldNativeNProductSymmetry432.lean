import ActualOldNativeNProductSymbol432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators
theorem actualOldNativeNProductSeam432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum)(i:Fin 4)
    (hJ:actualJSymbol (actualOrdinaryPoleStep S step) row.σout row.cdout row.outRoot
      (actualHistoryMomentumTranslate432 p (Pi.single i 1))=
      actualJSymbol (actualOrdinaryPoleStep S step) row.σout row.cdout row.outRoot p)
    (hJd:actualJSymbol (actualOrdinaryPoleStep S step) row.σout row.cdout row.outRoot
      (-(actualHistoryMomentumTranslate432 p (Pi.single i 1)))=
      actualJSymbol (actualOrdinaryPoleStep S step) row.σout row.cdout row.outRoot (-p))
    (hK:actualModifiedHinv (actualOrdinaryPoleStep S step) row.σout
      (actualHistoryMomentumTranslate432 p (Pi.single i 1))=
      actualModifiedHinv (actualOrdinaryPoleStep S step) row.σout p)
    (hC:actualOrdinaryC3root S step row (actualHistoryMomentumTranslate432 p (Pi.single i 1))=
      actualOrdinaryC3root S step row p):
    actualOrdinaryN S step row (actualHistoryMomentumTranslate432 p (Pi.single i 1))=
      actualOrdinaryN S step row p:=by
  ext a b
  cases a with
  | inl a=>simp [actualOrdinaryN,actualOrdinaryNtop,actualOrdinaryPj,actualComplexSymbolDual,hJ,hJd,hK]
  | inr a=>simp [actualOrdinaryN,actualOrdinaryNbottom,actualComplexSymbolDual,hC,hJd,hK,actualHistDnextPeriod432]
theorem actualOldNativeNProductReality432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum)(hp:∀i,(p i).im=0)
    (hJ:actualJSymbol (actualOrdinaryPoleStep S step) row.σout row.cdout row.outRoot (-p)=
      (actualJSymbol (actualOrdinaryPoleStep S step) row.σout row.cdout row.outRoot p).map star)
    (hK:actualModifiedHinv (actualOrdinaryPoleStep S step) row.σout (-p)=
      (actualModifiedHinv (actualOrdinaryPoleStep S step) row.σout p).map star)
    (hC:actualOrdinaryC3root S step row (-p)=(actualOrdinaryC3root S step row p).map star):
    actualOrdinaryN S step row (-p)=(actualOrdinaryN S step row p).map star:=by
  let O:=actualOrdinaryPoleStep S step
  let Jo:=actualJSymbol O row.σout row.cdout row.outRoot
  let H:=actualModifiedHinv O row.σout
  let C:=actualOrdinaryC3root S step row
  let Jd:=actualComplexSymbolDual Jo
  have hJd:Jd (-p)=(Jd p).map star:=by
    ext a b
    have h:=congrArg (fun A:Matrix HistDoubledTwo HistTwo ℂ=>A b a) hJ
    change Jo (-p) b a=star (Jo p b a) at h
    simp [Jd,actualComplexSymbolDual,h]
  have hD:=actualHistDnextConjReverse432 2 p hp
  have hP:actualOrdinaryPj S step row (-p)=(actualOrdinaryPj S step row p).map star:=by
    change Jo (-p)*H (-p)*Jd (-p)=(Jo p*H p*Jd p).map star
    rw [show Jo (-p)=(Jo p).map star from hJ,show H (-p)=(H p).map star from hK,hJd]
    simp only [actualMatrixConjMul432]
  have hNb:actualOrdinaryNbottom S step row (-p)=(actualOrdinaryNbottom S step row p).map star:=by
    change C (-p)*histDnext 2 (-p)*H (-p)*Jd (-p)=(C p*histDnext 2 p*H p*Jd p).map star
    rw [show C (-p)=(C p).map star from hC,hD,show H (-p)=(H p).map star from hK,hJd]
    simp only [actualMatrixConjMul432]
  ext a b
  cases a with
  | inl a=>
    change ((1:Matrix HistDoubledTwo HistDoubledTwo ℂ)-actualOrdinaryPj S step row (-p)) a b=
      star (((1:Matrix HistDoubledTwo HistDoubledTwo ℂ)-actualOrdinaryPj S step row p) a b)
    rw [hP]
    by_cases h:a=b <;> simp [Matrix.one_apply,h,Matrix.sub_apply,Matrix.map_apply]
  | inr a=>exact congrArg (fun A:Matrix HistThree HistDoubledTwo ℂ=>A a b) hNb
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeNProductSeam432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeNProductReality432
