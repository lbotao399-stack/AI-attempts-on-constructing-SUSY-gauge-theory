import ActualOldTNonprincipalAlgebra432

/-! Actual corrected nonprincipal T alias reverse conjugation,
all physical factors including the SAME two L^-4 factors,
no cancellation of nonprincipal s or principal limit. -/
set_option maxHeartbeats 500000
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOldTNonprincipalReality432(S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hodd:step.L%2=1)(p:HistMomentum)(l:HistAlias step.L)
    (hp:ActualHistoryRealCube432 p)(hEven:ActualHistoryEvenSplit432 S)
    (hPos:ActualHistoryPositiveSplitRealCube432 S)
    (hOPos:ActualHistoryRealPositiveSplit432 (actualOrdinaryPoleStep S step) p)
    (hSafe:S.s (histAliasMomentum step.L p l)≠0)
    (hH:actualRegularHsymbol S (-histAliasMomentum step.L p l)=(actualRegularHsymbol S (histAliasMomentum step.L p l)).map star)
    (hHo:actualRegularHsymbol (actualOrdinaryPoleStep S step) (-p)=
      (actualRegularHsymbol (actualOrdinaryPoleStep S step) p).map star)
    (hS:actualRegularHscalar S (-histAliasMomentum step.L p l)=star (actualRegularHscalar S (histAliasMomentum step.L p l)))
    (hO:actualRegularHscalar (actualOrdinaryPoleStep S step) (-p)=star (actualRegularHscalar (actualOrdinaryPoleStep S step) p)):
    actualTNonprincipalSymbol S step (-p) (actualOrdinaryNegativeAlias step l)=
      (actualTNonprincipalSymbol S step p l).map star:=by
  let k:=histAliasMomentum step.L p l
  let O:=actualOrdinaryPoleStep S step
  have hk:=actualHistoryAliasRealCube432 step.L step.hL p hp l
  have hkn:∀j,((-k) j).im=0:=by intro j; rw [Pi.neg_apply,Complex.neg_im,show (k j).im=0 from (hk j).1,neg_zero]
  have hF1:histF1Diag step k=(histF1Diag step (-k)).map star:=by
    simpa only [neg_neg] using actualHistF1ReverseConj432 step (-k) hkn
  have hF2:histF2Diag step k=(histF2Diag step (-k)).map star:=by
    simpa only [neg_neg] using actualHistF2ReverseConj432 step (-k) hkn
  have hG:Matrix.diagonal (S.Gmer (-k))=(Matrix.diagonal (S.Gmer k)).map star:=
    actualHistDiagReverseConj432 _ _ (actualOldGmerReverseConj432 S hEven k (hPos k hk) hSafe)
  have hGo:Matrix.diagonal (O.Ghat (-p))=(Matrix.diagonal (O.Ghat p)).map star:=
    actualHistDiagReverseConj432 _ _ (actualOldGhatReverseConj432 O
      (actualOrdinaryEvenSplitStep432 S step hEven hodd) p hOPos)
  obtain ⟨x,hx,hxe⟩:=(hPos k hk).s
  obtain ⟨y,hy,hye⟩:=hOPos.s
  have hs:S.s (-k)=star (S.s k):=by rw [hEven.s,hxe]; simp
  have hso:O.s (-p)=star (O.s p):=by rw [(actualOrdinaryEvenSplitStep432 S step hEven hodd).s,hye]; simp
  have hb:histLocalBoxPower step (-k)=star (histLocalBoxPower step k):=by
    unfold histLocalBoxPower
    rw [actualHistBoxConj432 step.L k (fun j=>(hk j).1),star_pow]
  have hbn:histLocalBoxPower step k=star (histLocalBoxPower step (-k)):=by rw [hb,star_star]
  have h1k:=actualHistD1ReverseConj432 k (fun j=>(hk j).1)
  have h1p:=actualHistD1ReverseConj432 p (fun j=>(hp j).1)
  have h1s:=actualHistD1StarReverseConj432 p (fun j=>(hp j).1)
  have hNeg:histAliasMomentum step.L (-p) (actualOrdinaryNegativeAlias step l)=-k:=
    actualOrdinaryNegativeAliasMomentum step hodd p l
  let a:ℂ:=1/(step.L:ℂ)^4
  let B:HistMomentum→ℂ:=fun q=>histLocalBoxPower step q*histLocalBoxPower step (-q)/
    ((step.L:ℂ)^8*(S.s q^2*actualRegularHscalar S q))
  let C:HistMomentum→ℂ:=fun q=>O.s q^2*actualRegularHscalar O q
  let D:HistMomentum→ℂ:=fun q=>O.s q*actualRegularHscalar O q
  have ha:a=star a:=by unfold a; rw [star_div₀,star_one,star_pow,star_natCast]
  have hB:B (-k)=star (B k):=by
    unfold B
    rw [neg_neg,star_div₀,star_mul',star_mul',star_mul',star_pow,star_pow,star_natCast,←hs,←hS,←hb,←hbn]
  have hC:C (-p)=star (C p):=by unfold C; rw [hso,hO,star_mul',star_pow]
  have hD:D (-p)=star (D p):=by unfold D; rw [hso,hO,star_mul']
  unfold actualTNonprincipalSymbol
  rw [hNeg]
  dsimp only
  change a • (actualRegularHsymbol S (-k)*histD1 (-k)*Matrix.diagonal (S.Gmer (-k))*
    histF1Diag step (-(-k))*histD1star (-p))+
    B (-k) • (histF2Diag step (-(-k))*(C (-p) • (1:Matrix HistTwo HistTwo ℂ)-
      D (-p) • (actualRegularHsymbol O (-p)*histD1 (-p)*Matrix.diagonal (O.Ghat (-p))*histD1star (-p))))=
    (a • (actualRegularHsymbol S k*histD1 k*Matrix.diagonal (S.Gmer k)*histF1Diag step (-k)*histD1star p)+
      B k • (histF2Diag step (-k)*(C p • (1:Matrix HistTwo HistTwo ℂ)-
       D p • (actualRegularHsymbol O p*histD1 p*Matrix.diagonal (O.Ghat p)*histD1star p)))).map star
  simp only [neg_neg]
  conv_lhs => rw [ha,hB,hC,hD,hH,h1k,hG,hF1,h1s,hF2,hHo,h1p,hGo]
  simp only [actualTMatMapAdd432,actualTMatMapSub432,actualTMatMapSmul432,actualTMatMapOne432,actualMatrixConjMul432]
  rfl

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldTNonprincipalReality432
