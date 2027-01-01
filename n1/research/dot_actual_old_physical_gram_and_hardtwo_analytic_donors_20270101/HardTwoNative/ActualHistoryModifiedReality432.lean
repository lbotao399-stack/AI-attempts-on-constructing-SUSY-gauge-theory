import ActualHistoryEvenMetric432
import ActualModifiedHistoryMetricRealPositive432

/-! True real ordinary conjugate-reversal of the actual modified
metric, from the actual even regular diagonal history and actual
signed exterior differential. Only real momentum claim is used
for the physical Fourier coefficient. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators ComplexOrder MatrixOrder

theorem actualMatrixConjMul432 {I J K:Type}[Fintype J]
    (A:Matrix I J ℂ)(B:Matrix J K ℂ):
    (A*B).map star=(A.map star)*(B.map star):=by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,star_sum,star_mul']

theorem actualMatrixConjInvOfUnit432 {I:Type}[Fintype I][DecidableEq I]
    (A:Matrix I I ℂ)(hA:IsUnit A):(A⁻¹).map star=(A.map star)⁻¹:=by
  symm
  apply Matrix.inv_eq_right_inv
  rw [←actualMatrixConjMul432,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA)]
  ext i j
  by_cases h:i=j <;> simp [Matrix.one_apply,h]

theorem actualHistDnextConjReverse432 (r:ℕ)(p:HistMomentum)(hp:∀i,(p i).im=0):
    histDnext r (-p)=(histDnext r p).map star:=by
  ext I J
  unfold histDnext
  simp only [Matrix.map_apply,star_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi:I.val.erase i=J.val
  · simp [hi]
    exact actualHistQStarReal432 p hp i
  · simp [hi]

theorem actualHistDnextStarConjReverse432 (r:ℕ)(p:HistMomentum)(hp:∀i,(p i).im=0):
    histDnextStar r (-p)=(histDnextStar r p).map star:=by
  have h:=actualHistDnextConjReverse432 r (-p) (fun i=>by simp [hp i])
  unfold histDnextStar
  ext I J
  simp only [neg_neg,Matrix.transpose_apply,Matrix.map_apply] at *
  exact congrFun (congrFun h J) I

theorem actualHistoryRegularDiagonalReal432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    (actualRegularHsymbol (actualDiagonalHistory steps) p).map star=
      actualRegularHsymbol (actualDiagonalHistory steps) p:=by
  ext i j
  by_cases h:i=j
  · subst j
    obtain ⟨x,hx,he⟩:=actualDiagonalHistoryHentryPositive432 steps hL hκ p hp i
    simp [actualRegularHsymbol,Matrix.diagonal_apply,he]
  · simp [actualRegularHsymbol,Matrix.diagonal_apply,h]

theorem actualHistoryModifiedHReality432
    (steps:List ActualOrdinaryHistoryStep)(hodd:∀s∈steps,s.L%2=1)
    (hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)(σ:ℝ)(hσ:0≤σ)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    actualModifiedH (actualDiagonalHistory steps) σ (-p)=
      (actualModifiedH (actualDiagonalHistory steps) σ p).map star:=by
  let S:=actualDiagonalHistory steps
  let H:=actualRegularHsymbol S p
  let K:=actualModifiedHinv S σ p
  have hEven:actualRegularHsymbol S (-p)=H:=
    actualHistoryEvenRegularH432 S
      (actualHistoryEvenSplitFold432 actualHardTwoPoleSplit steps actualHardTwoEvenSplit432 hodd) p
  have hH:H.map star=H:=actualHistoryRegularDiagonalReal432 steps hL hκ p hp
  have hHunit:IsUnit H:=(actualDiagonalHistoryHPosDefReal432 steps hL hκ p hp).isUnit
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
  have hKu:IsUnit K:=(actualModifiedHistoryHinvPosDefReal432 steps hL hκ σ hσ p hp).isUnit
  unfold actualModifiedH
  rw [hK,actualMatrixConjInvOfUnit432 K hKu]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistoryModifiedHReality432
