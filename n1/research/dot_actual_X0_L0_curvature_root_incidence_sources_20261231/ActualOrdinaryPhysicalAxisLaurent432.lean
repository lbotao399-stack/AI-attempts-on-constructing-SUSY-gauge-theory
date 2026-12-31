import ActualOrdinaryPhysicalX0Mesh432
import ActualOrdinaryPhysicalPairTransverseCount432

/-! Exact finite Laurent polynomial of an actual ordered axial
path, with explicit one-axis stored predecessor orientation.
No endpoint-only approximation to the complete pair bank. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators

theorem actualPhysicalRouteWaveCoeffReplicate432 (p:HistMomentum)(v:Fin 4→ℂ)(s:Step)(n:ℕ):
    actualPhysicalRouteWaveCoeff432 p v (List.replicate n s)=
      ∑k∈Finset.range n,(actualPhysicalStepPhase432 p s)^k*actualPhysicalStepAmplitude432 p v s:=by
  induction n with
  | zero=>simp [actualPhysicalRouteWaveCoeff432]
  | succ n ih=>
    rw [List.replicate_succ,actualPhysicalRouteWaveCoeff432,ih,Finset.sum_range_succ']
    simp_rw [pow_succ',mul_assoc]
    rw [←Finset.mul_sum]
    simp
    ring

def actualAxisLaurent432 (p:HistMomentum)(v:Fin 4→ℂ)(i:Fin 4)(z:ℤ):ℂ:=
  if z<0 then
    ∑k∈Finset.range z.natAbs,-Complex.exp (-Complex.I*p i*(k+1:ℕ))*v i
  else ∑k∈Finset.range z.natAbs,Complex.exp (Complex.I*p i*(k:ℕ))*v i

theorem actualPhysicalAxisRoutePolynomial432 (p:HistMomentum)(v:Fin 4→ℂ)(i:Fin 4)(z:ℤ):
    actualPhysicalRouteWaveCoeff432 p v (axisRoute i z)=actualAxisLaurent432 p v i z:=by
  unfold axisRoute actualAxisLaurent432
  split
  · rw [actualPhysicalRouteWaveCoeffReplicate432]
    apply Finset.sum_congr rfl
    intro k _
    simp only [actualPhysicalStepPhase432,actualPhysicalStepAmplitude432]
    rw [←Complex.exp_nat_mul,←mul_neg,←mul_assoc,←Complex.exp_add]
    congr 2
    push_cast
    ring
  · rw [actualPhysicalRouteWaveCoeffReplicate432]
    apply Finset.sum_congr rfl
    intro k _
    simp only [actualPhysicalStepPhase432,actualPhysicalStepAmplitude432]
    rw [←Complex.exp_nat_mul]
    congr 1
    ring

theorem actualPhysicalAxisRoutePhase432 (p:HistMomentum)(i:Fin 4)(z:ℤ):
    ((axisRoute i z).map (actualPhysicalStepPhase432 p)).prod=
      Complex.exp (Complex.I*p i*(z:ℂ)):=by
  unfold axisRoute
  by_cases h:z<0
  · simp only [h,if_true,List.map_replicate,List.prod_replicate,actualPhysicalStepPhase432]
    rw [←Complex.exp_nat_mul]
    congr 1
    have hz:(z.natAbs:ℂ)=-(z:ℂ):=by exact_mod_cast (Int.natAbs_of_nonpos h.le)
    rw [hz]
    ring
  · simp only [h,if_false,List.map_replicate,List.prod_replicate,actualPhysicalStepPhase432]
    rw [←Complex.exp_nat_mul]
    congr 1
    have hz:(z.natAbs:ℂ)=(z:ℂ):=by exact_mod_cast (Int.natAbs_of_nonneg (le_of_not_gt h))
    rw [hz]
    ring

/-- Literal four axis-order bank. An earlier complete segment
adds its full phase. Each axis segment keeps every stored read. -/
theorem actualPhysicalOrderedRoutePolynomial432 (p:HistMomentum)(v:Fin 4→ℂ)
    (π:FrameOrder)(z:LiftVector):
    actualPhysicalRouteWaveCoeff432 p v (actualOrderedLiftRoute π z)=
      actualAxisLaurent432 p v (π 0) (z (π 0))+
      Complex.exp (Complex.I*p (π 0)*(z (π 0):ℂ))*
      (actualAxisLaurent432 p v (π 1) (z (π 1))+
      Complex.exp (Complex.I*p (π 1)*(z (π 1):ℂ))*
      (actualAxisLaurent432 p v (π 2) (z (π 2))+
      Complex.exp (Complex.I*p (π 2)*(z (π 2):ℂ))*
        actualAxisLaurent432 p v (π 3) (z (π 3)))):=by
  unfold actualOrderedLiftRoute
  simp_rw [actualPhysicalRouteWaveCoeffAppend432,actualPhysicalAxisRoutePolynomial432,
    List.map_append,List.prod_append,actualPhysicalAxisRoutePhase432]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalOrderedRoutePolynomial432
