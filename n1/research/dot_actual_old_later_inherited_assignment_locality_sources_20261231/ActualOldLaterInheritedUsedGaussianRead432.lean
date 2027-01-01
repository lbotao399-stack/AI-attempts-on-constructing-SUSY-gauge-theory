import ActualOldLaterInheritedMarkAssignedStep432
import B7ActualOldComponentExplicitUsedMarginal432

/-! One reverse selected old Gaussian read for the actual
later, no-new-birth marked assignment. The literal prior
bank, actual selected region word, actual current resolved
O/C and graph/divisor appear in the chosen coefficient.
The used union contains every explicit Z numerical operand
AND full raw/repair callback closure. This is not the forward
CompleteRawStep probability read or an independent marginal. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851
open Step17Source.Occupied.HardTwo
open Matrix MeasureTheory
noncomputable section
variable {N M:ℕ+}{E S K Mark I RR:Type}{mult:E→ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))][Fintype Mark][LinearOrder Mark]
variable [Fintype I][DecidableEq I][Fintype RR]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val))
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)
variable (P:ActualOldMergedSelectedKRoster432 D K)
variable (O:ActualOldChronologicalInheritedOrder432 D R P)
variable (w:Windows I (Link N.val×Fin 3))(Rows0:Rows (Link N.val×Fin 3) RR)
variable (Sraw:Finset (Link N.val))(Zreads:Finset I)
local notation "Used" => actualOldComponentCoordinates432 w Sraw Zreads

/-- Actual fixed selected assignment evaluation across the
same used Gaussian chart. Structural equality of these
numerical banks and chosen labels across unused completions
is the physical read receipt (ActualOldCompleteExplicitReadAgreement432
and actual chosen prior/path equality), not inferred by
creating this family. -/
structure ActualOldLaterUsedAssignmentFamily432 where
  priorReads:Fin O.keys.length→Finset Mark→List Read
  oldBank:(Used→ℝ)→ActualOldChronologicalInheritedBank432
    (N:=N)(E:=E)(S:=S)(K:=K)(Mark:=Mark)(mult:=mult)
  wick:(Used→ℝ)→ActualOldResolvedWick432 N M Read
  comparison:(Used→ℝ)→ActualOldDuhamelReadWord432 (Slot N.val) Read
  oldBasis compBasis:Finset (SignedSlot (Slot N.val))
  assignment:∀z:Used→ℝ,ActualOldLaterInheritedWickAssignment432 (wick z) oldBasis compBasis
  graph:(Used→ℝ)→OldInheritedExt432 M.val

variable (B:ActualOldLaterUsedAssignmentFamily432 (Mark:=Mark) D R P O w Sraw Zreads)

/-- Exactly one complete chosen later coefficient before
the unused-coordinate integral. The original full selected
scalar role/guard/ratio/score weight is evaluated once on
the same used z, never on separate per-factor marginals. -/
def actualOldLaterUsedCoefficient432
    (odd:Mark→Bool)(J:Finset Mark)(h:ℝ)
    (choices:List (Finset Mark×Finset Mark))(divisor:ℂ)
    (weight:(Used→ℝ)→ℂ)(out:Finset (SignedSlot (Slot M.val)))
    (z:Used→ℝ):ℂ:=
  weight z*actualOutputCoefficient out
    (actualOldLaterInheritedMarkAssignedVector432 D R P O (B.oldBank z)
      (B.wick z) odd J h choices (B.comparison z)
      B.oldBasis B.compBasis divisor (B.graph z) (B.assignment z))

/-- The same actual one-law reverse selected read over
every unused coordinate is exact, including complex beta's
normalizer and physical g scale. The remaining used integral
keeps the entire actual coefficient and all original weights. -/
theorem actualOldLaterUsedGaussianRead432
    (odd:Mark→Bool)(J:Finset Mark)(h:ℝ)
    (choices:List (Finset Mark×Finset Mark))(divisor:ℂ)
    (weight:(Used→ℝ)→ℂ)(out:Finset (SignedSlot (Slot M.val)))
    (y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)(hC:(w.cov Rows0).PosDef):
    (∫ z:Used→ℝ,∫ u:{i:I // i∉Used}→ℝ,
      actualOldLaterUsedCoefficient432 D R P O w Sraw Zreads B odd J h choices divisor weight out z *
      actualComplexDensity (y⁻¹ • (w.cov Rows0)⁻¹) β
        (Sum.elim z u∘(actualUsedUnusedEquiv Used).symm))=
    ∫ z:Used→ℝ,
      actualOldLaterUsedCoefficient432 D R P O w Sraw Zreads B odd J h choices divisor weight out z *
      actualComplexDensity (actualHeldLocalPrecision w Rows0 Used y) β z:=by
  apply integral_congr_ae
  filter_upwards [] with z
  exact actualOldComponentGaussianFactor432 w Rows0 Sraw Zreads y hy β hβ hC z
    (actualOldLaterUsedCoefficient432 D R P O w Sraw Zreads B odd J h choices divisor weight out)

end
end Step17Source.Occupied.Marked
