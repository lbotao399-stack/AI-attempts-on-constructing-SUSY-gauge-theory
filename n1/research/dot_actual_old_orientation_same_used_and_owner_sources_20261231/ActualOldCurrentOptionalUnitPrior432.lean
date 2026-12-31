import ActualOldLaterPhysicalRoleBank432
import ActualOldEmittedPriorRoleBank432

/-! Current optional scalar occurrences of the original selected
gas are not inherited numerical E/K. Keep their EXACT role positions
and their empty external split mask; their value here is the scalar
unit if their physical Mayer values are in the same Used weight.
Never delete the structural labels or their complete guard/read
registry. The scalar extraction theorem is per chosen split, before
any signed sum, and division-free at zero. Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851
noncomputable section
variable {N:ℕ+}{G E K Optional Mark:Type}
  [Fintype G][DecidableEq G][Fintype E][Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
variable (D SLog:PathMatrix G G)
variable (mult:ActualStageExponentKey D SLog E→ℕ)
local notation "Role"=>ActualOldComponentInheritedRole432 D SLog mult
local notation "Prior"=>ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=fun e=>mult (.inl e))

def actualOldCurrentOptionalUnitPrior432(T:Prior):Prior:=
  {T with optional:=fun _=>1}

def actualOldCurrentOptionalRoleScalar432(T:Prior):Role→ℂ
  | .inl _=>1
  | .inr (.inl u)=>T.optional u
  | .inr (.inr _)=>1

theorem actualOldCurrentOptionalUnitEntry432(T:Prior)(u:Optional)(I:Finset Mark):
    actualOldLaterPhysicalRoleEntry432 D SLog mult
      (actualOldCurrentOptionalUnitPrior432 D SLog mult T) (.inr (.inl u)) I=
      if I=∅ then 1 else 0:=by
  simp [actualOldCurrentOptionalUnitPrior432,actualOldLaterPhysicalRoleEntry432]

theorem actualOldCurrentOptionalUnitE432(T:Prior)(e:Σe:E,Fin(mult (.inl e)))
    (I:Finset Mark):
    actualOldLaterPhysicalRoleEntry432 D SLog mult
      (actualOldCurrentOptionalUnitPrior432 D SLog mult T) (.inl e) I=T.oldE e I:=rfl

theorem actualOldCurrentOptionalUnitK432(T:Prior)(k:K)(I:Finset Mark):
    actualOldLaterPhysicalRoleEntry432 D SLog mult
      (actualOldCurrentOptionalUnitPrior432 D SLog mult T) (.inr (.inr k)) I=T.oldK k I:=rfl

theorem actualOldCurrentOptionalEntryScalar432(T:Prior)(r:Role)(I:Finset Mark):
    actualOldLaterPhysicalRoleEntry432 D SLog mult T r I=
      actualOldCurrentOptionalRoleScalar432 D SLog mult T r •
      actualOldLaterPhysicalRoleEntry432 D SLog mult
        (actualOldCurrentOptionalUnitPrior432 D SLog mult T) r I:=by
  rcases r with e|u|k
  · simp [actualOldCurrentOptionalRoleScalar432,actualOldCurrentOptionalUnitPrior432,
      actualOldLaterPhysicalRoleEntry432]
  · by_cases h:I=∅ <;>
      simp [actualOldCurrentOptionalRoleScalar432,actualOldCurrentOptionalUnitPrior432,
        actualOldLaterPhysicalRoleEntry432,h]
  · simp [actualOldCurrentOptionalRoleScalar432,actualOldCurrentOptionalUnitPrior432,
      actualOldLaterPhysicalRoleEntry432]

/-- Every original chosen split, including malformed or invalid
ones, with EXACT original order and list length. A zero Mayer
factor multiplies the original value; no division by it. -/
theorem actualOldCurrentOptionalChosenScalar432(T:Prior)(roles:List Role)
    (odd:Mark→Bool)(I:Finset Mark)(cs:List (Finset Mark×Finset Mark)):
    actualOldLaterPhysicalRoleChoice432 D SLog mult T roles odd I cs=
      ((roles.map (actualOldCurrentOptionalRoleScalar432 D SLog mult T)).prod) •
      actualOldLaterPhysicalRoleChoice432 D SLog mult
        (actualOldCurrentOptionalUnitPrior432 D SLog mult T) roles odd I cs:=by
  induction roles generalizing I cs with
  | nil=>
    simp [actualOldLaterPhysicalRoleChoice432]
  | cons r rs ih=>
    cases cs with
    | nil=>simp [actualOldLaterPhysicalRoleChoice432,actualOldChronologicalInheritedChoice432]
    | cons q qs=>
      by_cases h:Disjoint q.1 q.2 ∧ q.1∪q.2=I
      · simp only [actualOldLaterPhysicalRoleChoice432,List.map_cons,List.prod_cons,
          actualOldChronologicalInheritedChoice432,h,if_true]
        rw [actualOldCurrentOptionalEntryScalar432 D SLog mult T r q.1]
        have ht:=ih q.2 qs
        unfold actualOldLaterPhysicalRoleChoice432 at ht
        rw [ht]
        simp only [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul]
        ring_nf
      · simp [actualOldLaterPhysicalRoleChoice432,actualOldChronologicalInheritedChoice432,h]

/-- A direct genuine emitted E/K bank for the corrected partition.
No free numerical optional function can be populated here. -/
variable {Q Read:Type}[DecidableEq E][DecidableEq K]
def actualOldEmittedNextCurrentOptionalUnitPrior432
    (P:ActualOldEmittedPhysicalRoleSource432 (N:=N)(Q:=Q)(E:=E)(K:=K)(Mark:=Mark)(Read:=Read)):
    Prior:=
  actualOldEmittedNextPriorBank432 P (fun e=>mult (.inl e)) (fun _=>1)

theorem actualOldEmittedNextCurrentOptionalUnitValue432
    (P:ActualOldEmittedPhysicalRoleSource432 (N:=N)(Q:=Q)(E:=E)(K:=K)(Mark:=Mark)(Read:=Read))
    (u:Optional):
    (actualOldEmittedNextCurrentOptionalUnitPrior432 D SLog mult P).optional u=1:=rfl
end
end Step17Source.Occupied.Marked