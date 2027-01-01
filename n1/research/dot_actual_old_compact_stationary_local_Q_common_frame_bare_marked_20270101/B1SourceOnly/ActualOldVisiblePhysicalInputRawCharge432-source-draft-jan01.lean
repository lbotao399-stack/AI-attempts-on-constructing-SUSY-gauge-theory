import ActualOldVisibleLiteralInputChargeParts432
import ActualOldPhysicalPolynomialBranchCharge432

/-! Actual physical incoming and start inputs are the literal four charge
pieces of the same homogeneous field and covered projected Wick origin.
The raw polynomial at each actual lattice point is the original polyAt
ordered physical expansion. Nonzero source branch charge follows from
the proved eigen-input, not by rephasing a summand or output. -/
noncomputable section
open scoped BigOperators
open LatticeGap LatticeCharacter LevelFlow WeightTurn OrderedIndex
open XuGap.ActualFiniteSU2OverlapU01
namespace ActualOldVisiblePhysical432

variable {N : ℕ} [NeZero N]

theorem actualFieldPieceRawBranchCharge432
    (n : ℕ) (v : Field n) (J : Label →ₗ[ℂ] Raw)
    (hJ : WeightTurn.Lift J) (k : Fin 4)
    (a : ℝ) (U : Config N) (x : Site N)
    (b : ActualOldPhysicalPolynomialBranch432 N)
    (hb : b ∈ actualOldPhysicalPolynomialBranches432 a U x
      (J (takeLabel n ((actualFieldChargeParts432 n v).piece k))))
    (hn : b.2.1 ≠ 0) :
    (b.2.2.map actualOldNativeRawCharge432).sum = actualQuarterFin432 k := by
  apply actualOldPhysicalPolynomialBranchCharge432 a U x _ _
    (actualFieldChargeParts_physicalLift432 n v J hJ k) b hb hn

theorem actualOriginPieceRawBranchCharge432 {d : ℕ}
    (A : Start d) (hLift : WeightTurn.Lift A.lift)
    (v : Label) (k : Fin 4)
    (a : ℝ) (U : Config N) (x : Site N)
    (b : ActualOldPhysicalPolynomialBranch432 N)
    (hb : b ∈ actualOldPhysicalPolynomialBranches432 a U x
      ((actualOriginChargeParts432 A hLift v).piece k))
    (hn : b.2.1 ≠ 0) :
    (b.2.2.map actualOldNativeRawCharge432).sum = actualQuarterFin432 k := by
  apply actualOldPhysicalPolynomialBranchCharge432 a U x _ _
    ((actualOriginChargeParts432 A hLift v).eigen k) b hb hn

end ActualOldVisiblePhysical432
