import ActualOldLaterInheritedMarkAssignedStep432
import ActualPathAssignmentPostWickMass432

/-! Actual later inherited marked branch all-output positive
mass BEFORE the current Wick path sum, for one selected
external split tree and one chosen true whole Duhamel word.
Uses original actual row and pair budgets; h charged only
once on genuine old/comparison input slots. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualPathMatrixWickRead851 XuGap.ActualThreeListCompleteWick851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{E S K Mark:Type}{mult:E→ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))][Fintype Mark][LinearOrder Mark]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val))
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)
variable (P:ActualOldMergedSelectedKRoster432 D K)
variable (O:ActualOldChronologicalInheritedOrder432 D R P)
variable (T:ActualOldChronologicalInheritedBank432 (N:=N)(E:=E)(S:=S)(K:=K)(Mark:=Mark)(mult:=mult))
variable (W:ActualOldResolvedWick432 N M Read)
local notation "OP" => (actualOldResolvedOpen432 N M W).bank
local notation "CP" => (actualOldResolvedPair432 N M W).bank

local instance (A C:Finset (SignedSlot (Slot N.val))):
    Fintype (ActualOldLaterInheritedWickAssignment432 W A C):=by
  let key:=actualOldLaterInheritedThreeListKey432 A C
  letI (i:Fin _):Fintype (OpenOccurrence key OP i):=by
    letI : ∀out:SignedSlot (Slot M.val),Fintype (OP.Path (key i) out):=
      fun out=>OP.finite (key i) out
    infer_instance
  letI (i:Fin _)(j:ActualSlots (Slot N.val)):Fintype (CP.Path (key i) j):=
    CP.finite (key i) j
  unfold ActualOldLaterInheritedWickAssignment432 ActualPhysicalAssignment
  infer_instance

theorem actualOldLaterInheritedAssignedMass_bound432
    (odd:Mark→Bool)(I:Finset Mark)(h s b:ℝ)(hh:0<h)(hb:0<b)
    (hO:PathRow OP s)(hC:PathRow CP b)
    (hOw:weightGEOne OP)(hCw:weightGEOne CP)
    (choices:List (Finset Mark×Finset Mark))
    (u:ActualOldDuhamelReadWord432 (Slot N.val) Read)
    (A C:Finset (SignedSlot (Slot N.val)))(d0:ℂ)
    (G:OldInheritedExt432 M.val):
    (∑d:ActualOldLaterInheritedWickAssignment432 W A C,
      actualExteriorL1 (actualOldLaterInheritedMarkAssignedVector432 D R P O T W
        odd I h choices u A C d0 G d))≤
      ‖actualOutputCoefficient A (actualOldChronologicalInheritedChoice432 odd
        (O.keys.map (T.entry D R P)) I choices)‖ *
      ‖actualOutputCoefficient C (u.term.1 • actualComparisonCanonicalSymbol u.term.2)‖ *
      ‖d0‖ * actualExteriorL1 G * (h*s+2*Real.sqrt b)^(A.card+C.card):=by
  classical
  let key:=actualOldLaterInheritedThreeListKey432 A C
  let n:ℕ:=(actualOldThreeListWord ([]:List (OldRawIndex N.val))
    (A.sort (·≤·)) (C.sort (·≤·))).length
  let c0:ℂ:=actualOutputCoefficient A (actualOldChronologicalInheritedChoice432 odd
    (O.keys.map (T.entry D R P)) I choices) *
    actualOutputCoefficient C (u.term.1 • actualComparisonCanonicalSymbol u.term.2) * d0
  have hn:n=A.card+C.card:=by simp [n,actualOldThreeListWord]
  have hmass:=actualPathAssignmentPostWickMass_bound key OP CP h G ((h:ℂ)^n*c0)
  have hrow:=actualWeightedPathAssignmentMass_allOutput key OP CP h s b hh hb hO hC hOw hCw
  change (∑d:ActualPhysicalAssignment key OP CP,
    actualExteriorL1 (((h:ℂ)^n*c0) • (G*actualPathAssignmentVector key OP CP h d)))≤_
  calc
    _≤ ‖(h:ℂ)^n*c0‖*actualExteriorL1 G*actualWeightedPathAssignmentMass key OP CP h:=hmass
    _≤ ‖(h:ℂ)^n*c0‖*actualExteriorL1 G*(s+2*(Real.sqrt b/h))^n:=
      mul_le_mul_of_nonneg_left hrow (mul_nonneg (norm_nonneg _) (actualExteriorL1_nonneg _))
    _=_:=by
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
      have hv:h*(s+2*(Real.sqrt b/h))=h*s+2*Real.sqrt b:=by field_simp [ne_of_gt hh] <;> ring
      rw [←hv,mul_pow,←hn]
      simp only [c0,norm_mul]
      ring

end
end Step17Source.Occupied.Marked
