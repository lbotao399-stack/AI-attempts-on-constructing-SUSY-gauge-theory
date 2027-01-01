import ActualOldNativeWindowDeterminantNumericalRole432
import ActualOldNativeDetFullResolventLog432
/-! Exact log determinant coefficient signs: paired local plus
opposite signed actual and reference shifted tails, then the
separate u=0 covariance tail. This is a receiver for registered
signed tail sums, not a new analytic hypothesis removal. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory Set XuGap.ActualPhysicalWindowResidual851
open scoped Matrix BigOperators
variable {I:Type}[Fintype I][DecidableEq I]
local notation "G" => I×Fin 3
theorem actualOldNativeDetSignedRecombination432
    (A B:Matrix G G ℝ)(O P:NativeWindowRoster G)(m:ℝ)(hm:0<m)
    (hA:(A-m•(1:Matrix G G ℝ)).PosSemidef)(hB:(B-m•(1:Matrix G G ℝ)).PosSemidef)
    (hCur:∀i:G,IntegrableOn (fun u:ℝ=>((A+u•(1:Matrix G G ℝ))⁻¹-actualRtilde A O u) i i) (Ioi 0))
    (hRef:∀i:G,IntegrableOn (fun u:ℝ=>((B+u•(1:Matrix G G ℝ))⁻¹-actualRtilde B P u) i i) (Ioi 0))
    (hCurSum:∀i:G,(∑'k:ℕ,∑x:G,∑w:Fin k→G,
      actualFirstPhysicalDeterminantNegativeLog432 A B O P (.windowTail false i x k w))=
      -(1/2:ℝ)*(∫u in Ioi (0:ℝ),((A+u•(1:Matrix G G ℝ))⁻¹-actualRtilde A O u) i i))
    (hRefSum:∀i:G,(∑'k:ℕ,∑x:G,∑w:Fin k→G,
      actualFirstPhysicalDeterminantNegativeLog432 A B O P (.windowTail true i x k w))=
      (1/2:ℝ)*(∫u in Ioi (0:ℝ),((B+u•(1:Matrix G G ℝ))⁻¹-actualRtilde B P u) i i))
    (hCov:(∑'k:ℕ,∑i:G,∑w:Fin k→G,
      actualFirstPhysicalDeterminantNegativeLog432 A B O P (.covarianceTail i k w))=
        -(1/2:ℝ)*Real.log ((A*actualSymCovariance A O).det)):
    (∑e:I,actualFirstPhysicalDeterminantNegativeLog432 A B O P (.localPair e))+
      (∑i:G,∑'k:ℕ,∑x:G,∑w:Fin k→G,actualFirstPhysicalDeterminantNegativeLog432 A B O P (.windowTail false i x k w))+
      (∑i:G,∑'k:ℕ,∑x:G,∑w:Fin k→G,actualFirstPhysicalDeterminantNegativeLog432 A B O P (.windowTail true i x k w))+
      (∑'k:ℕ,∑i:G,∑w:Fin k→G,actualFirstPhysicalDeterminantNegativeLog432 A B O P (.covarianceTail i k w))=
        (1/2:ℝ)*(Real.log A.det-Real.log B.det-Real.log ((A*actualSymCovariance A O).det)):=by
  have hLocal(i:G):IntegrableOn (fun u:ℝ=>actualRtilde B P u i i-actualRtilde A O u i i) (Ioi 0):=by
    have heq:(fun u:ℝ=>actualRtilde B P u i i-actualRtilde A O u i i)=
      (fun u:ℝ=>((B+u•(1:Matrix G G ℝ))⁻¹-(A+u•(1:Matrix G G ℝ))⁻¹) i i-
        ((B+u•(1:Matrix G G ℝ))⁻¹-actualRtilde B P u) i i+
        ((A+u•(1:Matrix G G ℝ))⁻¹-actualRtilde A O u) i i):=by
      funext u
      simp only [Matrix.sub_apply]
      ring
    rw [heq]
    exact (((actualOldNativeSameWindowResolventDiffL1432 B A m hm hB hA i i).sub (hRef i)).add (hCur i))
  rw [actualFirstPhysicalLocalPair_sum432,hCov]
  simp_rw [hCurSum,hRefSum,actualFirstWindowPairedLocalLog432]
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  have hOne(i:G):
    (1/2:ℝ)*(∫u in Ioi (0:ℝ),actualRtilde B P u i i-actualRtilde A O u i i)+
       -(1/2:ℝ)*(∫u in Ioi (0:ℝ),((A+u•(1:Matrix G G ℝ))⁻¹-actualRtilde A O u) i i)+
       (1/2:ℝ)*(∫u in Ioi (0:ℝ),((B+u•(1:Matrix G G ℝ))⁻¹-actualRtilde B P u) i i)=
       (1/2:ℝ)*(∫u in Ioi (0:ℝ),((B+u•(1:Matrix G G ℝ))⁻¹-(A+u•(1:Matrix G G ℝ))⁻¹) i i):=by
    have he:(fun u:ℝ=>((B+u•(1:Matrix G G ℝ))⁻¹-(A+u•(1:Matrix G G ℝ))⁻¹) i i)=
      (fun u:ℝ=>(actualRtilde B P u i i-actualRtilde A O u i i)-
         ((A+u•(1:Matrix G G ℝ))⁻¹-actualRtilde A O u) i i+
         ((B+u•(1:Matrix G G ℝ))⁻¹-actualRtilde B P u) i i):=by
      funext u
      simp only [Matrix.sub_apply]
      ring
    let f:=fun u:ℝ=>actualRtilde B P u i i-actualRtilde A O u i i
    let g:=fun u:ℝ=>((A+u•(1:Matrix G G ℝ))⁻¹-actualRtilde A O u) i i
    let c:=fun u:ℝ=>((B+u•(1:Matrix G G ℝ))⁻¹-actualRtilde B P u) i i
    rw [he]
    change (1/2:ℝ)*(∫u in Ioi (0:ℝ),f u)+ -(1/2:ℝ)*(∫u in Ioi (0:ℝ),g u)+
      (1/2:ℝ)*(∫u in Ioi (0:ℝ),c u)=(1/2:ℝ)*(∫u in Ioi (0:ℝ),(f-g+c) u)
    have hf:IntegrableOn f (Ioi (0:ℝ)):=hLocal i
    have hg:IntegrableOn g (Ioi (0:ℝ)):=hCur i
    have hc:IntegrableOn c (Ioi (0:ℝ)):=hRef i
    have hIntAdd:(∫u in Ioi (0:ℝ),(f-g+c) u)=(∫u in Ioi (0:ℝ),(f-g) u)+(∫u in Ioi (0:ℝ),c u):=
      integral_add (hf.sub hg) hc
    have hIntSub:(∫u in Ioi (0:ℝ),(f-g) u)=(∫u in Ioi (0:ℝ),f u)-(∫u in Ioi (0:ℝ),g u):=
      integral_sub hf hg
    rw [hIntAdd,hIntSub]
    ring
  simp_rw [hOne]
  rw [←Finset.mul_sum]
  have hSum:(∑i:G,∫u in Ioi (0:ℝ),((B+u•(1:Matrix G G ℝ))⁻¹-(A+u•(1:Matrix G G ℝ))⁻¹) i i)=
        ∫u in Ioi (0:ℝ),Matrix.trace ((B+u•(1:Matrix G G ℝ))⁻¹-(A+u•(1:Matrix G G ℝ))⁻¹):=by
    unfold Matrix.trace
    exact (integral_finsetSum Finset.univ (fun i _=>actualOldNativeSameWindowResolventDiffL1432 B A m hm hB hA i i)).symm
  rw [hSum,actualOldNativeDetFullResolventLog432 A B m hm hA hB]
  ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetSignedRecombination432
