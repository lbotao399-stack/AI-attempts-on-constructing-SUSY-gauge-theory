import ActualOrdinaryPhysicalQuotientNoise432
import ActualOrdinarySignedSixFaceGram432

/-! Exact six physical sorted-face curl norm identity on the
actual fine alias row. High transverse potential is paid by
its actual raw H curvature Gram, not an assumed elliptic
gradient penalty or an additional longitudinal energy. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualOrdinaryAliasCurlNormSq432 (p:HistMomentum)(a:Fin 4→ℂ):ℝ:=
  ∑f:HistTwo,Complex.normSq (∑i:Fin 4,histD1 p f i*a i)

def actualOrdinaryAliasPotentialNormSq432 (a:Fin 4→ℂ):ℝ:=∑i:Fin 4,Complex.normSq (a i)

theorem actualOrdinarySixFaceLagrange432 (p:HistMomentum)(a:Fin 4→ℂ):
    actualOrdinaryAliasCurlNormSq432 p a=
      (∑i:Fin 4,Complex.normSq (histQ p i))*actualOrdinaryAliasPotentialNormSq432 a-
      Complex.normSq (∑i:Fin 4,star (histQ p i)*a i):=by
  unfold actualOrdinaryAliasCurlNormSq432 actualOrdinaryAliasPotentialNormSq432
  simp_rw [actualHistD1FaceRead432]
  rw [actualHistTwoUniv432]
  obtain ⟨a01,b01,a02,b02,a03,b03,a12,b12,a13,b13,a23,b23⟩:=actualHistFaceAxesSix432
  simp only [Finset.sum_insert,Finset.sum_singleton,a01,b01,a02,b02,a03,b03,a12,b12,a13,b13,a23,b23]
  simp [Fin.sum_univ_succ,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;> ring

theorem actualOrdinaryAliasCurlHighTransverse432
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ)
    (hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2)
    (l:HistAlias step.L)(hl:l≠histPrincipalAlias step.L step.hL):
    let k:=histAliasMomentum step.L p l
    let v:=actualOrdinaryQuotientFine432 step p a χ l
    actualOrdinaryAliasCurlNormSq432 k v=
      (histDelta k).re*actualOrdinaryAliasPotentialNormSq432 v:=by
  dsimp only
  let k:=histAliasMomentum step.L p l
  have hkr:∀i,(k i).im=0:=by
    intro i
    simp [k,histAliasMomentum,Complex.div_natCast_im,hr]
  have he:(∑i:Fin 4,star (histQ k i)*actualOrdinaryQuotientFine432 step p a χ l i)=0:=by
    simp_rw [←actualHistQStarReal432 k hkr]
    exact actualOrdinaryQuotientHighTransverse432 step hOdd p a χ hr hx l hl
  rw [actualOrdinarySixFaceLagrange432,he,Complex.normSq_zero,sub_zero,
      actualHistDeltaRealNormSum432 k hkr]
  simp_rw [Complex.normSq_eq_norm_sq]

theorem actualOrdinarySixFaceRawGramReal432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)(a:Fin 4→ℂ):
    (actualHistorySixFaceGram432 S p a a).re=
      ∑f:HistTwo,(actualRegularHentry S p f).re*
        Complex.normSq (∑i:Fin 4,histD1 p f i*a i):=by
  unfold actualHistorySixFaceGram432
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [mul_comm (star _),Complex.mul_conj]
  simp [Complex.mul_re]

theorem actualOrdinarySixFaceRawGramLower432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (a:Fin 4→ℂ)(h:ℝ)(hH:∀f:HistTwo,h≤(actualRegularHentry S p f).re):
    h*actualOrdinaryAliasCurlNormSq432 p a≤
      (actualHistorySixFaceGram432 S p a a).re:=by
  rw [actualOrdinarySixFaceRawGramReal432]
  unfold actualOrdinaryAliasCurlNormSq432
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun f _=>mul_le_mul_of_nonneg_right (hH f) (Complex.normSq_nonneg _))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinarySixFaceLagrange432
#print axioms Step17Source.Occupied.Marked.actualOrdinaryAliasCurlHighTransverse432
