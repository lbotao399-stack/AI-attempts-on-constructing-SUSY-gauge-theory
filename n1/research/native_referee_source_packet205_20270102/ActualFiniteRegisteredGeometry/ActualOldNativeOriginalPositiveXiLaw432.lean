
import OriginalActualRepairInstructionLaw851
import OriginalActualRepairSignedTagGroup851
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

abbrev ActualOriginalXiDraw432 (H:ℕ):Type:=
  DisplacementFields (n:=n) (384*(1000*H))×ScaledMarks n PhysicalSignedTagGroup

/-- Only genuine positive-weight draws of the original ξ law.
The complement has exactly zero original measure; this is not
conditioning or division by a fitted normalization. -/
abbrev ActualOriginalPositiveXi432(H:ℕ):Type:=
  {a:ActualOriginalXiDraw432 (n:=n) H//0 < instructionLaw (384*(1000*H)) a}

theorem actualOriginalXiLawNonneg432(H:ℕ)(a:ActualOriginalXiDraw432 (n:=n) H):
    0 ≤ instructionLaw (384*(1000*H)) a:=by
  unfold instructionLaw allDisplacementLaw scaledMarkLaw
  exact mul_nonneg (Finset.prod_nonneg (fun _ _=>cycleProductNonnegative _ _)) (by positivity)

/-- The positive-support original law retains total mass one on the
actual period admission. This is the stronger original displacement
law requirement 2R<n, not just the 2000H<n geometric threshold. -/
theorem actualOriginalPositiveXiMass432(H:ℕ)(hN:768000*H<n):
    ∑a:ActualOriginalPositiveXi432 (n:=n) H,instructionLaw (384*(1000*H)) a.val=1:=by
  classical
  let A:=ActualOriginalXiDraw432 (n:=n) H
  let w:A → ℝ:=instructionLaw (384*(1000*H))
  have hh:∑a:A,w a=1:=instructionMass _ (by omega)
  have hNone:∑a:{a:A//¬0<w a},w a.val=0:=by
    apply Finset.sum_eq_zero
    intro a _
    exact le_antisymm (le_of_not_gt a.property) (actualOriginalXiLawNonneg432 H a.val)
  have hsplit:=Fintype.sum_subtype_add_sum_subtype (fun a:A=>0<w a) w
  rw [hNone,add_zero] at hsplit
  exact hsplit.trans hh

end
end XuGap.ActualRepairInstructionOrbit851
#print axioms XuGap.ActualRepairInstructionOrbit851.actualOriginalPositiveXiMass432

namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance (q:ℕ)[NeZero q]:NeZero (384*q):=⟨by have hn:=NeZero.ne q;omega⟩

/-- Two literal independent positive ξ rosters on fine/coarse periods.
Actual original law product mass, with no new normalizing divisor. -/
theorem actualOriginalPositiveXiPairMass432(H:ℕ)(hf:768000*H<n)(hc:768000*H<m):
    ∑a:ActualOriginalPositiveXi432 (n:=n) H×ActualOriginalPositiveXi432 (n:=m) H,
      instructionLaw (384*(1000*H)) a.1.val *
      instructionLaw (384*(1000*H)) a.2.val=1:=by
  classical
  rw [Fintype.sum_prod_type]
  simp_rw [←Finset.mul_sum,actualOriginalPositiveXiMass432 H hc,mul_one]
  exact actualOriginalPositiveXiMass432 H hf

#print axioms actualOriginalPositiveXiPairMass432
end
end XuGap.ActualRepairInstructionOrbit851
