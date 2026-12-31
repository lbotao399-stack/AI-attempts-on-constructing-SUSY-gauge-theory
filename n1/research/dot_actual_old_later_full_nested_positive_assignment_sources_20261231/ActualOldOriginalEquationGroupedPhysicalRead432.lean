import ActualOldGroupedPhysicalDStrikeActual432
import ActualOldOriginalEquationGroupedPathRead432
import ActualOldPhysicalForceTwoCarrierRoster432
import ActualOriginalE2StartupRawRoster

/-! Literal old native E1/E2 raw physical local source
recovered from complete actual microscopic grouped path sums,
with no independent D/Ddot callback. Whole original normalized
startup scalar stays once, including undivided zero collars.
This closes this mathematical local numerical receiver only,
not actual full selected chronology or native replay. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
  XuGap.ActualU1AdmittedPolarityU01 XuGap.OriginalMeasure.Occupied
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]
variable {k:ℕ}
local notation "Path" => ActualOldFullGroupedDegreeLabel432 n k

theorem actualOldGroupedSiteDRead_actual432
    (hk:0<k)(hBudget:actualOldGroupedBudget432 k<1)
    (β:ℝ)(U:Config n)(hU:gaugeDensity β U≠0):
    ActualOldGroupedSiteDRead432 (k:=k) U:=by
  intro x ν a v w i j
  exact actualOldGroupedSymmetricSiteStrikeRead432 U x ν a v w i j
    (fun e b=>actualOldGroupedPhysicalDStrikeRead_actual432 hk hBudget β U hU e b v w i j)
    (fun e b=>actualOldGroupedActualDStrike_summable432 hk hBudget U e b v w i j)

/-- Actual E1 raw local row direct physical source; the
physical beta/h/t are held, even though β does not enter E1
local factor. No startup density multiplied here. -/
theorem actualOldOriginalE1PathCoefficient_actual432
    (hk:0<k)(hBudget:actualOldGroupedBudget432 k<1)
    (β h t:ℝ)(U:Config n)(hU:gaugeDensity β U≠0)(x:Site n)(α:Fin 2)(i:Slot n):
    originalE1Row h t U x α i=
      ∑a:Fin 3,∑b:Fin 2,∑' d:Path,
        actualOldEquationPathCoeff β h t U x α
          (.e1 a b i (actualOldFullGroupedDegreeDecode432 d)):=
  actualOldOriginalE1PathCoefficientRead432 hk hBudget U x α β h t i
    (actual_slack_admitted β U hU) (fun a b=>actualOldAdmittedSlackBlockCap432 k U β hU a b)

theorem actualOldOriginalE2OrdinaryRowPath_actual432
    (hk:0<k)(hBudget:actualOldGroupedBudget432 k<1)
    (β h t:ℝ)(U:Config n)(hU:gaugeDensity β U≠0)(x:Site n)(α:Fin 2)(i:Slot n):
    actualOldE2OrdinaryRow β h t U x α i=
      ∑ν:Fin 4,∑a:Fin 3,∑b:Fin 2,
        ((if actualOldLocalMinusSlot x a b=i then
            ∑q:Slot n,∑' d:Path,actualOldEquationPathCoeff β h t U x α
              (.e2Trace ν a b q (actualOldFullGroupedDegreeDecode432 d))
          else 0)+
          ∑' d:Path,actualOldEquationPathCoeff β h t U x α
            (.e2Row ν a b i (actualOldFullGroupedDegreeDecode432 d))):=
  actualOldOriginalE2OrdinaryRowPathRead432 U x α β h t i
    (actualOldGroupedSiteDRead_actual432 hk hBudget β U hU)

theorem actualOldOriginalE2OrdinaryTriplePath_actual432
    (hk:0<k)(hBudget:actualOldGroupedBudget432 k<1)
    (β h t:ℝ)(U:Config n)(hU:gaugeDensity β U≠0)(x:Site n)(α:Fin 2)(i j q:Slot n):
    actualOldE2OrdinaryTriple β h t U x α i j q=
      ∑ν:Fin 4,∑l:Slot n,∑' d:Path,
        actualOldEquationPathCoeff β h t U x α
          (.e2Triple ν i j l q (actualOldFullGroupedDegreeDecode432 d)):=
  actualOldOriginalE2OrdinaryTriplePathRead432 U x α β h t i j q
    (actualOldGroupedSiteDRead_actual432 hk hBudget β U hU)

/-- Exact complete raw normalized E1 polynomial as genuine
ordered singleton roster, on the original supported physical
configuration. Same whole original startup gauge scalar once. -/
theorem actualOldE1NormalizedGroupedRaw_actual432
    (hk:0<k)(hBudget:actualOldGroupedBudget432 k<1)
    (β h t:ℝ)(U:Config n)(hU:gaugeDensity β U≠0)(x:Site n)(α:Fin 2):
    actualOldE1NormalizedRawInput β h t U x α=
      (startupGauge β U:ℂ) • ∑i:Slot n,
        (∑a:Fin 3,∑b:Fin 2,∑' d:Path,
          actualOldEquationPathCoeff β h t U x α
            (.e1 a b i (actualOldFullGroupedDegreeDecode432 d))) • gen (axis i):=by
  unfold actualOldE1NormalizedRawInput originalE1Bra
  rw [actualOldRawSingletonExpansion]
  simp_rw [actualOldOriginalE1PathCoefficient_actual432 hk hBudget β h t U hU x α]

/-- Actual old E2 ordinary singleton/triple coefficient lists
can be read through exact grouped physical path sums inside
one ordinary raw exterior polynomial. The density force
roster is the already separate true two-carrier source,
not assigned another ordinary startup product. -/
theorem actualOldE2OrdinaryGroupedRaw_actual432
    (hk:0<k)(hBudget:actualOldGroupedBudget432 k<1)
    (β h t:ℝ)(U:Config n)(hU:gaugeDensity β U≠0)(x:Site n)(α:Fin 2):
    actualOldE2OrdinaryBra β h t U x α=
      (∑i:Slot n,
        (∑ν:Fin 4,∑a:Fin 3,∑b:Fin 2,
          ((if actualOldLocalMinusSlot x a b=i then
              ∑q:Slot n,∑' d:Path,actualOldEquationPathCoeff β h t U x α
                (.e2Trace ν a b q (actualOldFullGroupedDegreeDecode432 d))
            else 0)+
            ∑' d:Path,actualOldEquationPathCoeff β h t U x α
              (.e2Row ν a b i (actualOldFullGroupedDegreeDecode432 d)))) • gen (axis i))+
      ∑i:Slot n,∑j:Slot n,∑q:Slot n,
        (∑ν:Fin 4,∑l:Slot n,∑' d:Path,
          actualOldEquationPathCoeff β h t U x α
            (.e2Triple ν i j l q (actualOldFullGroupedDegreeDecode432 d))) •
            (gen (axis i)*gen (axis j)*gen (axis q)):=by
  unfold actualOldE2OrdinaryBra
  rw [actualOldRawSingletonExpansion]
  simp_rw [actualOldOriginalE2OrdinaryRowPath_actual432 hk hBudget β h t U hU x α,
    actualOldOriginalE2OrdinaryTriplePath_actual432 hk hBudget β h t U hU x α]

end
end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldGroupedSiteDRead_actual432
