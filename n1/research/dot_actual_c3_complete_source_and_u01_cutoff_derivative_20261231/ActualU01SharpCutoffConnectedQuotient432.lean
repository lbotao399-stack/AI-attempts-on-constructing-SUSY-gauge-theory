import ActualU01SharpCutoffOriginalPolynomial432
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Exact old original U01 one marked physical failed-face derivative
and same-denominator connected quotient. The integrated polynomial
proof partitions the actual physical failed count, so no analytic
differentiation of Borel tests and no division by z/Pfaffian. -/
noncomputable section
namespace XuGap
open MeasureTheory
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01
open scoped BigOperators

variable {n:ℕ}[NeZero n]

def actualOldSharpComplexMarked432 (η:ℝ)(z:ℂ)(U:Config n)(p:OldPlaquetteIndex n):ℂ:=
  if p∈actualOldStartupFailed432 η U then
    z^((actualOldStartupFailed432 η U).card-1)
  else 0

/-- The actual real scalar marker equals the same failed count power
among other faces, even at z=0. -/
theorem actualOldSharpMarkedRealCount432 (η z:ℝ)(U:Config n)(p:OldPlaquetteIndex n):
    (actualOldSharpMarkedScalar432 η z U p:ℂ)=
      actualOldSharpComplexMarked432 η (z:ℂ) U p:=by
  classical
  by_cases hp:p∈actualOldStartupFailed432 η U
  · unfold actualOldSharpMarkedScalar432 actualOldSharpComplexMarked432
    rw [if_pos hp,if_pos hp]
    have h:
        (∏q∈(Finset.univ:Finset (OldPlaquetteIndex n)).erase p,
          actualOldSharpScalar432 η z U q)=
          ∏q∈(actualOldStartupFailed432 η U).erase p,
            actualOldSharpScalar432 η z U q:=by
      symm
      refine Finset.prod_subset (fun q hq=>Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hq).1,Finset.mem_univ _⟩) ?_
      intro q hq hn
      have hq':q∉actualOldStartupFailed432 η U:=by
        intro hf
        exact hn (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1,hf⟩)
      simp [actualOldSharpScalar432,hq']
    rw [h]
    have he:(∏q∈(actualOldStartupFailed432 η U).erase p,
        actualOldSharpScalar432 η z U q)=
        z^((actualOldStartupFailed432 η U).card-1):=by
      calc
        _=∏q∈(actualOldStartupFailed432 η U).erase p,z:=by
          apply Finset.prod_congr rfl
          intro q hq
          simp [actualOldSharpScalar432,(Finset.mem_erase.mp hq).2]
        _=_:=by rw [Finset.prod_const,Finset.card_erase_of_mem hp]
    rw [he,Complex.ofReal_pow]
  · simp [actualOldSharpMarkedScalar432,actualOldSharpComplexMarked432,hp]

theorem actualOldSharpComplexMarkedSum432 (η:ℝ)(z:ℂ)(U:Config n):
    (∑p:OldPlaquetteIndex n,actualOldSharpComplexMarked432 η z U p)=
      ((actualOldStartupFailed432 η U).card:ℂ)*
        z^((actualOldStartupFailed432 η U).card-1):=by
  unfold actualOldSharpComplexMarked432
  rw [←Finset.sum_filter]
  simp [Finset.sum_const,nsmul_eq_mul]

def actualOldSharpComplexMarkedIntegral432 (η:ℝ)(F:Config n→ℂ)
    (z:ℂ)(p:OldPlaquetteIndex n):ℂ:=
  ∫ U:Config n,F U*actualOldSharpComplexMarked432 η z U p ∂linkMeasure n

theorem actualOldSharpCountFactorIntegrable432 (η:ℝ)(F:Config n→ℂ)
    (hF:Integrable F (linkMeasure n))
    (hPart:∀j:ActualOldSharpCountIndex432 n,
      MeasurableSet {U:Config n|actualOldSharpCount432 η U=j})
    (a:ActualOldSharpCountIndex432 n→ℂ):
    Integrable (fun U:Config n=>F U*a (actualOldSharpCount432 η U))
      (linkMeasure n):=by
  classical
  have hInt(j:ActualOldSharpCountIndex432 n):
      Integrable (fun U:Config n=>if actualOldSharpCount432 η U=j then F U else 0)
        (linkMeasure n):=by
    convert hF.indicator (hPart j) using 1
    funext U
    by_cases hp:actualOldSharpCount432 η U=j <;> simp [Set.indicator,hp]
  have he:(fun U:Config n=>F U*a (actualOldSharpCount432 η U))=
      fun U=>∑j:ActualOldSharpCountIndex432 n,a j*
        (if actualOldSharpCount432 η U=j then F U else 0):=by
    funext U
    let j0:=actualOldSharpCount432 η U
    rw [Finset.sum_eq_single j0]
    · simp [j0,mul_comm]
    · intro j _ hj
      have hne:actualOldSharpCount432 η U≠j:=Ne.symm hj
      simp [hne]
    · simp
  rw [he]
  exact integrable_finsetSum _ (fun j _=>(hInt j).const_mul (a j))

theorem actualOldSharpMarkedIntegralIntegrable432 (η:ℝ)(F:Config n→ℂ)
    (hF:Integrable F (linkMeasure n))
    (hPart:∀j:ActualOldSharpCountIndex432 n,
      MeasurableSet {U:Config n|actualOldSharpCount432 η U=j})
    (p:OldPlaquetteIndex n)(hFace:MeasurableSet {U:Config n|p∈actualOldStartupFailed432 η U})
    (z:ℂ):
    Integrable (fun U:Config n=>F U*actualOldSharpComplexMarked432 η z U p)
      (linkMeasure n):=by
  let F' := fun U:Config n=>if p∈actualOldStartupFailed432 η U then F U else 0
  have hF':Integrable F' (linkMeasure n):=by
    convert hF.indicator hFace using 1
    funext U
    by_cases hp:p∈actualOldStartupFailed432 η U <;> simp [F',Set.indicator,hp]
  have hi:=actualOldSharpCountFactorIntegrable432 η F' hF' hPart
    (fun j=>z^(j.val-1))
  convert hi using 1
  funext U
  by_cases hp:p∈actualOldStartupFailed432 η U <;>
    simp [actualOldSharpComplexMarked432,F',actualOldSharpCount432,hp]

/-- Integrated exact scalar derivative in actual physical face
markers (not an independent source integrand). -/
theorem actualOldSharpPhysicalMarkerDeriv432 (η:ℝ)(F:Config n→ℂ)
    (hF:Integrable F (linkMeasure n))
    (hPart:∀j:ActualOldSharpCountIndex432 n,
      MeasurableSet {U:Config n|actualOldSharpCount432 η U=j})
    (hFace:∀p:OldPlaquetteIndex n,
      MeasurableSet {U:Config n|p∈actualOldStartupFailed432 η U})
    (z:ℂ):
    HasDerivAt (actualOldSharpComplexIntegral432 η F)
      (∑p:OldPlaquetteIndex n,actualOldSharpComplexMarkedIntegral432 η F z p) z:=by
  have h:=actualOldSharpComplexIntegralDeriv432 η F hF hPart z
  have he:
      (∫ U:Config n,F U*((actualOldSharpCount432 η U).val:ℂ)*
        z^((actualOldSharpCount432 η U).val-1) ∂linkMeasure n)=
        ∑p:OldPlaquetteIndex n,actualOldSharpComplexMarkedIntegral432 η F z p:=by
    unfold actualOldSharpComplexMarkedIntegral432
    rw [←integral_finsetSum _
      (fun p _=>actualOldSharpMarkedIntegralIntegrable432 η F hF hPart p (hFace p) z)]
    apply integral_congr_ae
    filter_upwards [] with U
    rw [←Finset.mul_sum,actualOldSharpComplexMarkedSum432]
    simp [actualOldSharpCount432,mul_assoc]
  rwa [he] at h

/-- Exact connected quotient derivative for the same integrable
original numerator and vacuum gauge integrands (F,W). A single common
finite law and denominator, even if individual W(U)=0. -/
theorem actualOldSharpConnectedQuotientDeriv432 (η:ℝ)(F W:Config n→ℂ)
    (hF:Integrable F (linkMeasure n))(hW:Integrable W (linkMeasure n))
    (hPart:∀j:ActualOldSharpCountIndex432 n,
      MeasurableSet {U:Config n|actualOldSharpCount432 η U=j})
    (hFace:∀p:OldPlaquetteIndex n,
      MeasurableSet {U:Config n|p∈actualOldStartupFailed432 η U})
    (z:ℂ)(hZ:actualOldSharpComplexIntegral432 η W z≠0):
    HasDerivAt (fun s:ℂ=>actualOldSharpComplexIntegral432 η F s/
      actualOldSharpComplexIntegral432 η W s)
      (∑p:OldPlaquetteIndex n,
        (actualOldSharpComplexMarkedIntegral432 η F z p/
          actualOldSharpComplexIntegral432 η W z-
          (actualOldSharpComplexIntegral432 η F z/
            actualOldSharpComplexIntegral432 η W z)*
          (actualOldSharpComplexMarkedIntegral432 η W z p/
            actualOldSharpComplexIntegral432 η W z))) z:=by
  have hN:=actualOldSharpPhysicalMarkerDeriv432 η F hF hPart hFace z
  have hD:=actualOldSharpPhysicalMarkerDeriv432 η W hW hPart hFace z
  have h:=hN.div hD hZ
  convert h using 1
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_div,←Finset.sum_div]
  field_simp [hZ]
  ring

end
end XuGap
#print axioms XuGap.actualOldSharpPhysicalMarkerDeriv432
#print axioms XuGap.actualOldSharpConnectedQuotientDeriv432
