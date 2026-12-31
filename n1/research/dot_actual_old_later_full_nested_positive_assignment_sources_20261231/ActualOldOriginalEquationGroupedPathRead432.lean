import ActualOldGroupedPhysicalDStrikeRead432
import ActualOldEquationRawPathTerms

/-! Literal OLD E1/E2 ordinary raw path coefficient recovery.
The actual trace is over all true physical slots, the contact
singleton has its physical local j, and the triple keeps true
charge matrix internal index l and ordered three exterior
slots. Uses the grouped native D and actual physical symmetric
Ddot source; actual startup density enters separately once. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]
variable {k:ℕ}
local notation "Path" => ActualOldFullGroupedDegreeLabel432 n k

/-- Exact physical forward/backward site Ddot from same
single-link grouped strike theorem. Actual backward Ad
factor is held, no second differentiation or other field. -/
theorem actualOldGroupedSymmetricSiteStrikeRead432
    (U:Config n)(x:Site n)(ν:Fin 4)(a:Fin 3)(v w:Site n)(i j:OldFermionFiber)
    (hSingle:∀e b,originalPhysicalStrike (fun V=>overlap V (v,i) (w,j)) e b U=
      ∑' d:Path,actualOldGroupedDPathStrike (actualOldGroupedCutoff k) U e b v w
        (actualOldFullGroupedDegreeDecode432 d) i j)
    (hSum:∀e b,Summable (fun d:Path=>actualOldGroupedDPathStrike
      (actualOldGroupedCutoff k) U e b v w (actualOldFullGroupedDegreeDecode432 d) i j)):
    originalSymmetricDiracStrike U x ν a (v,i) (w,j)=
      ∑' d:Path,actualOldTrueGroupedDPathSiteStrike U x ν a v w
        (actualOldFullGroupedDegreeDecode432 d) i j:=by
  classical
  unfold originalSymmetricDiracStrike originalSymmetricSiteStrike
  simp_rw [hSingle]
  unfold actualOldTrueGroupedDPathSiteStrike actualOldGroupedDPathSiteStrike
  rw [tsum_add (hSum _ _) (summable_finset_sum _ (fun b _=>
    (hSum (retreat x ν,ν) b).mul_left _)),tsum_finset_sum]
  · simp_rw [tsum_mul_left]
  · exact fun b _=>(hSum (retreat x ν,ν) b).mul_left _

/-- Actual E1 opposite chirality deletes only native identity
half. Every actual clover and true grouped sign path remains.
No normalized vacuum weight inserted in this local coefficient. -/
theorem actualOldOriginalE1PathCoefficientRead432
    (hk:0<k)(hBudget:actualOldGroupedBudget432 k<1)
    (U:Config n)(x:Site n)(α:Fin 2)(β h t:ℝ)(i:Slot n)
    (hSlack:‖slack (wilsonH U)‖≤1023/1024)
    (hBall:∀a b:Site n,actualOldBlockHSsq (actualOldSiteBlock ((slack (wilsonH U))^k) a b)≤
      12*(1023/1024:ℝ)^(2*k)):
    originalE1Row h t U x α i=
      ∑a:Fin 3,∑b:Fin 2,∑' d:Path,
        actualOldEquationPathCoeff β h t U x α
          (.e1 a b i (actualOldFullGroupedDegreeDecode432 d)):=by
  classical
  unfold originalE1Row
  by_cases hi:originalMinusSlot i=true
  · simp only [hi,if_true,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    have hne:(x,(originalPlusIndex b,a))≠i:=by
      intro h
      rw [←h] at hi
      fin_cases b <;> decide at hi
    rw [actualOldFullGroupedDRead_offDiagonal432 hk hBudget U x i.1
      (originalPlusIndex b,a) i.2 hne hSlack hBall]
    simp [actualOldEquationPathCoeff,hi,←tsum_mul_left,mul_assoc]
  · simp [actualOldEquationPathCoeff,hi]

/-- Common exact grouped site Ddot read for every actual
site strike and endpoint, already supplied by previous
theorem and the literal supported derivative series. -/
def ActualOldGroupedSiteDRead432 (U:Config n):Prop:=
  ∀x ν a v w i j,originalSymmetricDiracStrike U x ν a (v,i) (w,j)=
    ∑' d:Path,actualOldTrueGroupedDPathSiteStrike U x ν a v w
      (actualOldFullGroupedDegreeDecode432 d) i j

/-- Actual E2 ordinary singleton trace and local row recovered
from exactly their positive physical labels, before using
the normalized ordinary startup scalar (once). -/
theorem actualOldOriginalE2OrdinaryRowPathRead432
    (U:Config n)(x:Site n)(α:Fin 2)(β h t:ℝ)(i:Slot n)
    (hD:ActualOldGroupedSiteDRead432 (k:=k) U):
    actualOldE2OrdinaryRow β h t U x α i=
      ∑ν:Fin 4,∑a:Fin 3,∑b:Fin 2,
        ((if actualOldLocalMinusSlot x a b=i then
            ∑q:Slot n,∑' d:Path,actualOldEquationPathCoeff β h t U x α
              (.e2Trace ν a b q (actualOldFullGroupedDegreeDecode432 d))
          else 0)+
          ∑' d:Path,actualOldEquationPathCoeff β h t U x α
            (.e2Row ν a b i (actualOldFullGroupedDegreeDecode432 d))) :=by
  classical
  unfold actualOldE2OrdinaryRow
  by_cases hi:originalMinusSlot i=true
  · simp only [hi,if_true,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ν _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases hm:actualOldLocalMinusSlot x a b=i
    · simp only [actualOldLocalMinusSlot] at hm
      simp [actualOldEquationPathCoeff,actualOldLocalMinusSlot,hi,hm,Matrix.trace,
        hD,←Finset.mul_sum,←tsum_mul_left]
      ring
    · simp [actualOldEquationPathCoeff,actualOldLocalMinusSlot,hi,hm,hD,←tsum_mul_left]
      ring
  · have hm:∀a b,actualOldLocalMinusSlot x a b≠i:=by
      intro a b h
      exact hi (h ▸ actualOldLocalMinusSlotCharge x a b)
    simp [actualOldEquationPathCoeff,hi,hm]

/-- Exact physical charge/Dirac product in original full
triple field-order coefficient. The actual internal charge
slot l never becomes an extra exterior letter. -/
theorem actualOldOriginalE2OrdinaryTriplePathRead432
    (U:Config n)(x:Site n)(α:Fin 2)(β h t:ℝ)(i j q:Slot n)
    (hD:ActualOldGroupedSiteDRead432 (k:=k) U):
    actualOldE2OrdinaryTriple β h t U x α i j q=
      ∑ν:Fin 4,∑l:Slot n,∑' d:Path,
        actualOldEquationPathCoeff β h t U x α
          (.e2Triple ν i j l q (actualOldFullGroupedDegreeDecode432 d)):=by
  classical
  unfold actualOldE2OrdinaryTriple
  by_cases hi:i.1=x∧originalTripleChargeMinus i j q
  · simp only [hi,if_true,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ν _
    rw [Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp [actualOldEquationPathCoeff,hi,hD,←tsum_mul_left]
    ring
  · simp [actualOldEquationPathCoeff,hi]

end
end XuGap.ActualMicroscopicRowsU01
