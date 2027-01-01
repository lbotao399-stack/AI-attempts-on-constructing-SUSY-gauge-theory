import ActualOldRawCanonicalChronology432
import ActualOldEquationRawPathTerms
import ActualWeightedPathAssignmentMass432
import ActualPathAssignmentPostWickMass432

/-! Old original raw marked term, canonicalized in its literal
old slotOrder, to the EXISTING actual positive physical three
list assignment sum. Complete output exterior mass is bounded
BEFORE the final signed sum over assignments. This is a finite
source leaf, not a supplied final output scalar or target-count
bound. The old normalized E/K source density term enters through
the actual inherited scalar coefficient once. The cross-version
4.19 raw source to 4.32 path donor imports are not replayed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListOpenPairPaths851
open OriginalActualThreeListArgumentMatrices948
open XuGap.ActualPathMatrixWickRead851 XuGap.ActualWickGeneratedBase851
open XuGap.ActualThreeListCompleteWick851 XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualRecordPathAssignments851
open scoped BigOperators Matrix
variable {n m k:ℕ}[NeZero n][NeZero m]
variable [LinearOrder (SignedSlot (Slot m))]

local instance oldOpenOccurrenceFinite {K Out:Type}[Fintype K][Fintype Out]
    {d:ℕ}(key:Fin d↪K)(O:PathMatrix K Out)(i:Fin d):
    Fintype (OpenOccurrence key O i):=by
  letI:∀out:Out,Fintype (O.Path (key i) out):=fun out=>O.finite (key i) out
  infer_instance

local instance oldPairOccurrenceFinite {K:Type}[Fintype K]
    {d:ℕ}(key:Fin d↪K)(C:PathMatrix K K)(i:Fin d)(j:K):
    Fintype (C.Path (key i) j):=C.finite (key i) j

/-- Exact raw equation path term with its physical slot word,
and a signed canonicalization of that entire actual raw word
including the retained raw follower. Inherited/comparison
words already have their literal canonical ordered forms. -/
structure ActualOldMarkedPathBranch (x:Site n) where
  q : ActualOldEquationRawPath n k
  follower : List (Slot n)
  raw : List (OldRawIndex n)
  rawSign : ℂ
  canonical : actualOldRawCanonical (actualOldEquationPathWord x q++follower)
    =some (rawSign,raw)
  old comparison : List (SignedSlot (Slot n))
  oldDistinct : old.Nodup
  comparisonDistinct : comparison.Nodup

variable {x:Site n}(B:ActualOldMarkedPathBranch (k:=k) x)

def actualOldMarkedBranchKey :
    Fin (actualOldThreeListWord B.raw B.old B.comparison).length ↪ ActualSlots (Slot n):=
  actualOldThreeListKey B.raw B.old B.comparison
    ((actualOldRawCanonicalLength _ _ _ B.canonical).2.2.imp fun _ _ h=>ne_of_lt h)
    B.oldDistinct B.comparisonDistinct

/-- Same relative raw phase as the full chronological first
list. rhoOld is the actual inherited E/K scalar coefficient
with its correct ordinary or genuine marked density role;
d0 is the actual first divisor. Never additionally multiply
the full startupGauge after choosing rhoOld. -/
def actualOldMarkedBranchScalar (β h t:ℝ)(U:Config n)(α:Fin 2)
    (rhoOld rhoComparison d0:ℂ):ℂ:=
  actualOldEquationPathCoeff β h t U x α B.q*
    B.rawSign*Complex.I^(actualOldEquationPathWord x B.q++B.follower).length*
    rhoOld*rhoComparison*d0

variable (Pplus J Pc Pminus P M Mc:PathMatrix (Slot n) (Slot n))
    (Ep:PathMatrix (Slot m) (Slot n))(Eh:PathMatrix (Slot n) (Slot m))

/-- Fully chosen path assignments of the literal physical
three-list branch, with actual P1 as P/Pc, compatible
M/Ep/Eh from the distinct original P0/S/graph. -/
def actualOldMarkedBranchAssignmentMass
    (β h t:ℝ)(U:Config n)(α:Fin 2)(rhoOld rhoComparison d0:ℂ)
    (G:ExteriorAlgebra ℂ (SignedSlot (Slot m)→₀ℂ)):ℝ:=
  let key:=actualOldMarkedBranchKey B
  let O:=actualOpenPath Pplus J Pc Pminus P Ep Eh
  let C:=actualContinuedPairPath Pplus J Pc Pminus P M Mc
  let c:=actualOldMarkedBranchScalar B β h t U α rhoOld rhoComparison d0
  h^((actualOldThreeListWord B.raw B.old B.comparison).length)*
    ∑d:ActualPhysicalAssignment key O C,
      actualExteriorL1 (c • (G*actualPathAssignmentVector key O C h d))

/-- One true assignment branch, all signed output coefficients.
The raw coefficient remains its actual physical path term;
the real E/K scalar and guard are not separately normalized.
After the positive path-assignment bound, the remaining scalar
and graph envelope is precisely the actual all-chart physical
role price, not inferred here. -/
theorem actualOldMarkedBranchAssignmentMass_bound
    (β h t:ℝ)(U:Config n)(α:Fin 2)(rhoOld rhoComparison d0:ℂ)
    (G:ExteriorAlgebra ℂ (SignedSlot (Slot m)→₀ℂ))
    (s b:ℝ)(hh:0<h)(hb:0<b)
    (hO:PathRow (actualOpenPath Pplus J Pc Pminus P Ep Eh) s)
    (hPair:PathRow (actualContinuedPairPath Pplus J Pc Pminus P M Mc) b)
    (hOw:weightGEOne (actualOpenPath Pplus J Pc Pminus P Ep Eh))
    (hPw:weightGEOne (actualContinuedPairPath Pplus J Pc Pminus P M Mc)):
    actualOldMarkedBranchAssignmentMass B Pplus J Pc Pminus P M Mc Ep Eh
        β h t U α rhoOld rhoComparison d0 G ≤
      ‖actualOldEquationPathCoeff β h t U x α B.q‖ *
        ‖rhoOld‖*‖rhoComparison‖*‖d0‖*actualExteriorL1 G*
        (h*(s+2*(Real.sqrt b/h)))^
          (actualOldThreeListWord B.raw B.old B.comparison).length:=by
  let key:=actualOldMarkedBranchKey B
  let O:=actualOpenPath Pplus J Pc Pminus P Ep Eh
  let C:=actualContinuedPairPath Pplus J Pc Pminus P M Mc
  let c:=actualOldMarkedBranchScalar B β h t U α rhoOld rhoComparison d0
  let d:= (actualOldThreeListWord B.raw B.old B.comparison).length
  have hW:=actualPathAssignmentPostWickMass_bound key O C h G c
  have hmass:actualWeightedPathAssignmentPreSum432 key O C h =
      actualWeightedPathAssignmentMass key O C h := rfl
  rw [hmass] at hW
  have hA:=actualWeightedPathAssignmentMass_allOutput key O C h s b hh hb hO hPair hOw hPw
  have hcanon:=actualOldRawCanonicalLength _ _ _ B.canonical
  have hc:‖c‖=‖actualOldEquationPathCoeff β h t U x α B.q‖*
      ‖rhoOld‖*‖rhoComparison‖*‖d0‖:=by
    unfold c actualOldMarkedBranchScalar
    simp [norm_mul,hcanon.1,norm_pow,Complex.norm_I]
  calc
    _≤h^d*(‖c‖*actualExteriorL1 G*actualWeightedPathAssignmentMass key O C h):=
      mul_le_mul_of_nonneg_left hW (by positivity)
    _≤h^d*(‖c‖*actualExteriorL1 G*(s+2*(Real.sqrt b/h))^d):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA (by positivity)) (by positivity)
    _=_:=by rw [hc,mul_pow]; ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldMarkedBranchAssignmentMass_bound
