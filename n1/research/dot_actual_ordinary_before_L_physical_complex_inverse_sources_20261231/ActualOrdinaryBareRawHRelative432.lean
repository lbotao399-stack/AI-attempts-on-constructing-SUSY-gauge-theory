import ActualOrdinaryPhysicalX0RelativeWeighted432
import ActualHistoryUniformBoxCauchyShrink432

/-! Actual inherited bare raw H derivative on its common before-L
analytic strip. The true current alias shift is μδ; use the
already actual uniform entry bound, not a new arbitrary H. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators

theorem actualOrdinaryBareRawHRelative432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(p:HistMomentum)
    (hp:(fun i=>(p i).re)∈physicalMomentumBox)
    (hSmall:actualX0ResidueImagSize432 p<actualBareUniformHWidth432 J κmin/2)
    (l:HistAlias step.L)(f:HistTwo):
    let k:=histAliasMomentum step.L p l
    let kR:=histAliasMomentum step.L (actualX0ResidueRealMomentum432 p) l
    ‖actualRegularHentry (actualOrdinaryBareDiagonalHistory432 steps) k f-
      actualRegularHentry (actualOrdinaryBareDiagonalHistory432 steps) kR f‖≤
      (8*actualBareUniformMetricUpper432 J κmin/actualBareUniformHWidth432 J κmin)*
        actualX0ResidueImagSize432 p/(step.L:ℝ):=by
  dsimp only
  let w:=actualBareUniformHWidth432 J κmin
  let M:=actualBareUniformMetricUpper432 J κmin
  let k:=histAliasMomentum step.L p l
  let kR:=histAliasMomentum step.L (actualX0ResidueRealMomentum432 p) l
  let H:=fun q:HistMomentum=>actualRegularHentry (actualOrdinaryBareDiagonalHistory432 steps) q f
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hL1:1≤(step.L:ℝ):=by exact_mod_cast (show 1≤step.L by omega)
  obtain ⟨hw,hw',hA',_⟩:=actualOrdinaryBareUniformMetricAnalytic432 J steps hA hJ κmin hmin hκ
  have hM:0≤M:=by
    unfold M actualBareUniformMetricUpper432
    have hh:=actualBareUniformHRealLowerPositive432 J κmin hmin
    positivity
  have hB:∀q∈actualHistoryComplexBox432 w,‖H q‖≤M:=fun q hq=>
    (actualOrdinaryBareUniformMetricEntryBounds432 J steps hA hJ κmin hmin hκ q hq f).2
  have hH:∀q∈actualHistoryComplexBox432 w,AnalyticAt ℂ H q:=by
    intro q hq
    have hh:=hA' q hq
    have he:∀x,actualRegularHsymbol (actualOrdinaryBareDiagonalHistory432 steps) x f f=H x:=by
      intro x; simp [H,actualRegularHsymbol]
    exact (by simpa only [he] using ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp hh) f)) f))
  have hRalias:=actualA0FineAliasMomentumInBox432 step hOdd (fun i=>(p i).re) hp l
  have hRe:∀i,(k i).re=physicalAliasMomentum step.L (fun j=>(p j).re) l i:=by
    intro i; simp [k,histAliasMomentum,physicalAliasMomentum,Complex.div_natCast_re,Int.cast_sub]
  have hkr:∀i,kR i=((k i).re:ℂ):=fun i=>actualOrdinaryAliasRealPart432 step p l i
  have hkR:kR∈actualHistoryComplexBox432 (w/2):=by
    intro i
    rw [hkr,hRe]
    have h:=hRalias i
    simp
    constructor
    · rw [abs_lt]; constructor <;> linarith [h.1,h.2]
    · positivity
  have hk:k∈actualHistoryComplexBox432 (w/2):=by
    intro i
    constructor
    · rw [hRe,abs_lt]; have h:=hRalias i; constructor <;> linarith [h.1,h.2]
    · unfold k
      rw [actualHistAliasImag432 step.L step.hL p l i,abs_div,abs_of_pos hL]
      have hi:|(p i).im|≤actualX0ResidueImagSize432 p:=Finset.single_le_sum
        (fun j _=>abs_nonneg _) (Finset.mem_univ i)
      have hAbs:0≤|(p i).im|:=abs_nonneg _
      exact (div_le_self hAbs hL1).trans_lt (hi.trans_lt hSmall)
  have hD:∀q∈actualHistoryComplexBox432 (w/2),DifferentiableAt ℂ H q:=fun q hq=>
    (hH q (actualHistorySmallBallInside432 w hw q hq (Metric.mem_ball_self (by positivity)))).differentiableAt
  have hder:∀q∈actualHistoryComplexBox432 (w/2),‖fderiv ℂ H q‖≤8*M/w:=
    fun q hq=>actualHistoryUniformFDerivBound432 H w M hw hM hH hB q hq
  have hLip:‖H k-H kR‖≤(8*M/w)*‖k-kR‖:=
    (actualHistoryComplexBoxConvex432 (w/2)).norm_image_sub_le_of_norm_fderiv_le hD hder hkR hk
  have hdist:‖k-kR‖≤actualX0ResidueImagSize432 p/(step.L:ℝ):=by
    rw [←dist_eq_norm]
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    rw [dist_eq_norm,hkr]
    have he:‖k i-((k i).re:ℂ)‖=|(k i).im|:=by
      rw [show k i-((k i).re:ℂ)=Complex.I*((k i).im:ℂ) by apply Complex.ext <;> simp]
      simp [norm_mul,Complex.norm_real]
    rw [he]
    unfold k
    rw [actualHistAliasImag432 step.L step.hL p l i,abs_div,abs_of_pos hL]
    exact div_le_div_of_nonneg_right
      (Finset.single_le_sum (fun j _=>abs_nonneg _) (Finset.mem_univ i)) hL.le
  exact hLip.trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdist (by positivity))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryBareRawHRelative432
