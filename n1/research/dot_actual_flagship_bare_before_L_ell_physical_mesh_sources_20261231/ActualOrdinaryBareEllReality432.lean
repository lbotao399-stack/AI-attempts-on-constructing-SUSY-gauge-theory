import ActualOrdinaryBareUniformEll432
import ActualPositiveContourReality432

/-! Actual ordinary-only positive ell reality. The actual bare
even split folds over true odd histories, then positive contour
reflection t↦1−t supplies the real physical coefficients. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators Matrix ComplexOrder MatrixOrder

theorem actualBareHistoryRegularDiagonalReal432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    (actualRegularHsymbol (actualOrdinaryBareDiagonalHistory432 steps) p).map star=
      actualRegularHsymbol (actualOrdinaryBareDiagonalHistory432 steps) p:=by
  ext i j
  by_cases h:i=j
  · subst j
    obtain ⟨x,hx,he⟩:=actualOrdinaryBareHentryPositive432 steps hL hκ p hp i
    simp [actualRegularHsymbol,Matrix.diagonal_apply,he]
  · simp [actualRegularHsymbol,Matrix.diagonal_apply,h]

theorem actualBareHistoryModifiedHReality432
    (steps:List ActualOrdinaryHistoryStep)(hodd:∀s∈steps,s.L%2=1)
    (hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)(σ:ℝ)(hσ:0≤σ)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    actualModifiedH (actualOrdinaryBareDiagonalHistory432 steps) σ (-p)=
      (actualModifiedH (actualOrdinaryBareDiagonalHistory432 steps) σ p).map star:=by
  let S:=actualOrdinaryBareDiagonalHistory432 steps
  let H:=actualRegularHsymbol S p
  let K:=actualModifiedHinv S σ p
  have hEven:actualRegularHsymbol S (-p)=H:=
    actualHistoryEvenRegularH432 S
      (actualHistoryEvenSplitFold432 actualOrdinaryBarePoleSplit432 steps actualOrdinaryBareEvenSplit432 hodd) p
  have hH:H.map star=H:=actualBareHistoryRegularDiagonalReal432 steps hL hκ p hp
  have hHunit:IsUnit H:=(actualOrdinaryBareHPosDefReal432 steps hL hκ p hp).isUnit
  have hHi:(H⁻¹).map star=H⁻¹:=by rw [actualMatrixConjInvOfUnit432 H hHunit,hH]
  have hK:actualModifiedHinv S σ (-p)=K.map star:=by
    unfold K actualModifiedHinv
    rw [hEven,actualHistDnextConjReverse432 2 p (fun i=>(hp i).1),
      actualHistDnextStarConjReverse432 2 p (fun i=>(hp i).1)]
    have he:(-- keep the actual inverse on both ends
        H⁻¹*histDnextStar 2 p*histDnext 2 p*H⁻¹).map star=
        H⁻¹*(histDnextStar 2 p).map star*(histDnext 2 p).map star*H⁻¹:=by
      simp only [actualMatrixConjMul432,hHi]
    ext i j
    simp only [Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_add,map_mul,Complex.conj_ofReal]
    rw [←show (H⁻¹).map star i j=star (H⁻¹ i j) from rfl,hHi]
    rw [←show (H⁻¹*histDnextStar 2 p*histDnext 2 p*H⁻¹).map star i j=
      star ((H⁻¹*histDnextStar 2 p*histDnext 2 p*H⁻¹) i j) from rfl,he]
  have hKu:IsUnit K:=(actualBareModifiedHistoryHinvPosDefReal432 steps hL hκ σ hσ p hp).isUnit
  unfold actualModifiedH
  rw [hK,actualMatrixConjInvOfUnit432 K hKu]

theorem actualBareEllContourAvoidsSpectrum432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (h:ActualBareEllStageRootInterval432 steps row)
    (p:HistMomentum)(hp:p∈actualHistoryRealCompact432 (3*Real.pi/2))(t:ℝ):
    actualEllContourPoint432 row t∉spectrum ℂ (actualBareEllModifiedDifference432 steps row p):=by
  intro hz
  obtain ⟨x,hx,hx',he⟩:=h.spectral p hp _ hz
  have hd:=actualEllContourDistance432 row (h.lowerPos.le.trans h.lowerUpper) t
  rw [he,←Complex.ofReal_sub,Complex.norm_real] at hd
  have hbound:|x-(row.fineRoot.lower+row.fineRoot.upper)/2|≤
      (row.fineRoot.upper-row.fineRoot.lower)/2:=by
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  linarith [h.lowerPos]

theorem actualOrdinaryBareEllReality432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualBareUniformRowChoice432 J κmin row)
    (p:HistMomentum)(hp:p∈actualHistoryRealCompact432 (3*Real.pi/2)):
    actualEllSymbol (actualOrdinaryBareDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot (-p)=
      (actualEllSymbol (actualOrdinaryBareDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot p).map star:=by
  have hL:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
  have hOdd:∀s∈steps,s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1
  have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  obtain ⟨hr,hx⟩:=actualHistRealCompactCoordinates432 p hp
  have hReal:ActualHistoryRealCube432 p:=fun i=>⟨hr i,(hx i).trans_lt (by linarith [Real.pi_pos])⟩
  have hMod:=actualBareHistoryModifiedHReality432 steps hOdd hL hκ0 row.σfine hRow.σnonneg p hReal
  let D:=actualBareEllModifiedDifference432 steps row
  have hD:D (-p)=(D p).map star:=by
    unfold D actualBareEllModifiedDifference432
    rw [hMod]
    ext i j
    by_cases h:i=j <;> simp [Matrix.sub_apply,Matrix.smul_apply,Matrix.map_apply,Matrix.one_apply,h]
  have hRoot:=actualBareEllStageRootIntervalFromUniformHistory432 J steps hA hJ κmin hmin hκ row hRow
  apply actualPositiveContourRootConj432 row.fineRoot.lower row.fineRoot.upper D D p (-p)
    hRow.rootPos hRow.rootOrdered hD
  intro t
  have hNo:=actualBareEllContourAvoidsSpectrum432 steps row hRoot p hp t
  change IsUnit (algebraMap ℂ (Matrix HistTwo HistTwo ℂ)
    (actualEllContourPoint432 row t)-D p)
  exact spectrum.isUnit_resolvent hNo

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryBareEllReality432
