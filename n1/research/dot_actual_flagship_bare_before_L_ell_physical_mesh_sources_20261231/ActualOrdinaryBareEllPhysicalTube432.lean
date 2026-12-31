import ActualOrdinaryBareEllReality432
import ActualPhysicalSymbolCoverFourier432
import ActualFlagshipBarePhysicalStationaryRows432

/-! Ordinary-only actual bare ell symbol, full true uniform
physical complex box receipt, and actual physical coefficient
normalization. It is ready for the scalar four-axis contour
theorem without assuming any bare Fourier tail. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set

def actualBareEllScalar432 (steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(a b:HistTwo)(p:HistMomentum):ℂ:=
  actualEllSymbol (actualOrdinaryBareDiagonalHistory432 steps)
    row.σfine row.cdfine row.fineRoot p a b

def actualBareEllPhysicalScalar432 (steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(a b:HistTwo)(p:Momentum):ℂ:=
  actualBareEllScalar432 steps row a b (fun i=>(p i:ℂ))

theorem actualBareEllScalarUniformTube432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualBareUniformRowChoice432 J κmin row)
    (a b:HistTwo):
    let w:=actualBareUniformContourWidth432 J κmin row
    0<w ∧ DifferentiableOn ℂ (actualBareEllScalar432 steps row a b) (actualHistoryComplexBox432 w) ∧
    (∀p∈actualHistoryComplexBox432 w,
       ‖actualBareEllScalar432 steps row a b p‖≤actualBareUniformEllCap432 J κmin row) ∧
    (∀p i,p∈actualHistoryComplexBox432 w →
      actualHistoryMomentumTranslate432 p (Pi.single i 1)∈actualHistoryComplexBox432 w →
      actualBareEllScalar432 steps row a b
        (actualHistoryMomentumTranslate432 p (Pi.single i 1))=
        actualBareEllScalar432 steps row a b p):=by
  let w:=actualBareUniformContourWidth432 J κmin row
  obtain ⟨hw,hwMod,_⟩:=actualOrdinaryBareUniformContourAnalyticSafe432 J steps hA hJ κmin hmin hκ row hRow 0
  obtain ⟨hMod,hModH,_⟩:=actualOrdinaryBareUniformModifiedDetNonzero432 J steps hA hJ κmin hmin hκ
    row.σfine hRow.σnonneg
  have hH:=actualOrdinaryBareUniformMetricAnalytic432 J steps hA hJ κmin hmin hκ
  refine ⟨hw,actualOrdinaryBareUniformEllDifferentiable432 J steps hA hJ κmin hmin hκ row hRow a b,
    (fun p hp=>actualOrdinaryBareUniformEllEntryBound432 J steps hA hJ κmin hmin hκ row hRow p hp a b),?_⟩
  intro p i hp hq
  have hSmall:∀p∈actualHistoryComplexBox432 w,p∈actualHistoryComplexBox432
      (actualBareUniformHWidth432 J κmin):=by
    intro x hx j
    exact ⟨(hx j).1.trans_le (by dsimp [w]; linarith),(hx j).2.trans_le (by dsimp [w]; linarith)⟩
  have he:=hH.2.2.2 p i (hSmall p hp) (hSmall _ hq)
  exact congrFun (congrFun (actualEllSymbolSeamFromRegular432 (actualOrdinaryBareDiagonalHistory432 steps)
    row.σfine row.cdfine row.fineRoot p (Pi.single i 1) he) a) b

theorem actualBareEllPhysicalScalarReality432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualBareUniformRowChoice432 J κmin row)
    (a b:HistTwo)(p:Momentum)(hp:p∈physicalMomentumBox):
    actualBareEllPhysicalScalar432 steps row a b (-p)=
      star (actualBareEllPhysicalScalar432 steps row a b p):=by
  have hpC:(fun i=>(p i:ℂ))∈actualHistoryRealCompact432 (3*Real.pi/2):=by
    refine ⟨p,?_,rfl⟩
    constructor
    · intro i; linarith [(hp i).1,Real.pi_pos]
    · intro i; linarith [(hp i).2,Real.pi_pos]
  have hE:=actualOrdinaryBareEllReality432 J steps hA hJ κmin hmin hκ row hRow _ hpC
  simpa [actualBareEllPhysicalScalar432,actualBareEllScalar432,Pi.neg_apply] using
    congrFun (congrFun hE a) b

theorem actualBareEllPhysicalScalarCoeff432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (a b:HistTwo)(z:LiftVector):
    (actualPhysicalScalarComplexCoeff432 (actualBareEllPhysicalScalar432 steps row a b) z).re=
      actualFlagshipBareEllCoeff432 steps row z a b:=rfl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBareEllScalarUniformTube432
