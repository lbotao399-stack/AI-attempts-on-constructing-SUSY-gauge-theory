import ActualOldUniformJGram432
import ActualHistoryModifiedReality432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix ComplexOrder MatrixOrder
theorem actualOldHistoryRegularDiagonalReal432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    (actualRegularHsymbol (actualOldDiagonalHistory432 steps) p).map star=
      actualRegularHsymbol (actualOldDiagonalHistory432 steps) p:=by
  ext i j
  by_cases h:i=j
  · subst j
    obtain ⟨x,hx,he⟩:=actualOldDiagonalHistoryHentryPositive432 steps hL hκ p hp i
    simp [actualRegularHsymbol,Matrix.diagonal_apply,he]
  · simp [actualRegularHsymbol,Matrix.diagonal_apply,h]

theorem actualOldHistoryModifiedHReality432
    (steps:List ActualOrdinaryHistoryStep)(hodd:∀s∈steps,s.L%2=1)
    (hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)(σ:ℝ)(hσ:0≤σ)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    actualModifiedH (actualOldDiagonalHistory432 steps) σ (-p)=
      (actualModifiedH (actualOldDiagonalHistory432 steps) σ p).map star:=by
  let S:=actualOldDiagonalHistory432 steps
  let H:=actualRegularHsymbol S p
  let K:=actualModifiedHinv S σ p
  have hEven:actualRegularHsymbol S (-p)=H:=
    actualHistoryEvenRegularH432 S
      (actualHistoryEvenSplitFold432 actualOldBarePoleSplit432 steps (actualOrdinaryBareEvenSplit432) hodd) p
  have hH:H.map star=H:=actualOldHistoryRegularDiagonalReal432 steps hL hκ p hp
  have hHunit:IsUnit H:=(actualOldDiagonalHistoryHPosDefReal432 steps hL hκ p hp).isUnit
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
    simp only [Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,star_add,star_mul',Complex.conj_ofReal]
    rw [show star (σ:ℂ)=(σ:ℂ) by exact Complex.conj_ofReal σ]
    change H⁻¹ i j + (σ:ℂ) * _ = star (H⁻¹ i j) + (σ:ℂ) * star ((H⁻¹*histDnextStar 2 p*histDnext 2 p*H⁻¹) i j)
    rw [←show (H⁻¹).map star i j=star (H⁻¹ i j) from rfl,hHi]
    rw [←show (H⁻¹*histDnextStar 2 p*histDnext 2 p*H⁻¹).map star i j=
      star ((H⁻¹*histDnextStar 2 p*histDnext 2 p*H⁻¹) i j) from rfl,he]
  have hKu:IsUnit K:=(actualOldModifiedHistoryHinvPosDefReal432 steps hL hκ σ hσ p hp).isUnit
  unfold actualModifiedH
  rw [hK,actualMatrixConjInvOfUnit432 K hKu]


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldHistoryModifiedHReality432
