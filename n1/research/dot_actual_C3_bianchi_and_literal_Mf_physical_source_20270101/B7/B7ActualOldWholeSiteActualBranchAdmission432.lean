import B7ActualOldPregraphPriorGuardOwnerRoster432
import B7ActualOldWholeSitePotentialMatchingActual432

/-! Complete actual original tensor record admission leaf
for the existing selected branch. The finite geometric
matching has already been discharged from the genuine
ordered record; full E/K guard owner roster is constructed
from exact selected keys independently of surviving basis.
Actual comparison and remaining whole-branch legality
retained, not inferred from coefficient. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{G E Seed K Optional Leg Read:Type}
  [Fintype G][DecidableEq G][Fintype E][DecidableEq E]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
  [Fintype Leg][DecidableEq Leg][LinearOrder Leg]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (D SLog:PathMatrix G G)
local instance : Fintype (ActualPostGraphKey D):=by
  letI:∀i j:G,Fintype (D.Path i j):=D.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLog):=by
  letI:∀i:G,Fintype (SLog.Path i i):=fun i=>SLog.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable (mult:ActualStageExponentKey D SLog E→ℕ)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Key"=>ActualSelectedGasKey Bank
variable (keys:List Key)
variable (W:ActualOldResolvedWick432 N M Read)(w:ActualOldResolvedWickExternal432 W)
local notation "OP"=>actualOldResolvedOpen432 W
local notation "CP"=>actualOldResolvedPair432 W
variable {k:ℕ}(key:Fin k↪ActualSlots (Slot N.val))(leg:Fin k≃Leg)
variable (d:ActualPhysicalAssignment key OP.bank CP.bank)
variable (m:ActualOldGeometricDecodedMatching432 key d)
variable (own:Leg→Key)(ownReads:Leg→List Read)(guardReads:Key→List Read)
variable (eligible:Key→Prop)
local notation "R"=>actualOldDecodeWholeSiteTensor432 W w key leg d m own ownReads guardReads eligible
local notation "Q"=>actualOldPregraphWholeSiteAllPriorOwners432 D SLog mult Bset Kset O R keys

/-- Other true original whole-branch constraints (including
comparison word/empty raw reads, actual numbered geometric
root/guard/cs/bs compatibility, all original current
scalar/mandatory/repair/chart metadata) remain outside
the structural geometric matching and prior owner tests.
No numerical profile or nonzero test introduced here. -/
def actualOldWholeSiteActualBranchAdmission432(other:Prop):Prop:=
  Q.admitted ∧ other

/-- For this actual original decoded branch the matching
part is automatic. The remaining tests are exactly all
actual original leg-owner eligibility incl comparisons,
all numbered E/K owner eligibility including zero-leg,
and the rest of original branch legalities. -/
theorem actualOldWholeSiteActualBranchAdmission_iff432(other:Prop):
    actualOldWholeSiteActualBranchAdmission432 D SLog mult Bset Kset O keys W w key leg d m
      own ownReads guardReads eligible other↔
    (∀i:Leg,eligible (own i)) ∧
      (∀o∈actualOldPregraphPriorGuardOwnerRoster432 D SLog mult Bset Kset O keys,eligible o) ∧ other:=by
  have hm:=actualOldDecodeWholeSiteJointMatching432 W w key leg d m own ownReads guardReads eligible
  constructor
  · rintro ⟨⟨⟨hmatch,hleg⟩,hprior⟩,hother⟩
    exact ⟨hleg,hprior,hother⟩
  · rintro ⟨hleg,hprior,hother⟩
    exact ⟨⟨⟨hm,hleg⟩,hprior⟩,hother⟩

/-- This is the fixed-record branch admission check passed
to actual register only after the ACTUAL whole-tensor
numbered source/owner equivalence. Pure O insertion into
the existing fixed Bank keeps that admission identical
when remaining genuine whole-branch constraints agree.
No arbitrary pAllowed equality theorem. -/
theorem actualOldWholeSiteActualBranchOptionalInsert432
    (l r:List Key)(q:Key)(u:Optional)
    (h:actualOldComponentInheritedRole432 D SLog mult Bset Kset O q=some (.inr (.inl u)))
    (other other':Prop)(ho:other↔other'):
    actualOldWholeSiteActualBranchAdmission432 D SLog mult Bset Kset O (l++q::r)
      W w key leg d m own ownReads guardReads eligible other↔
    actualOldWholeSiteActualBranchAdmission432 D SLog mult Bset Kset O (l++r)
      W w key leg d m own ownReads guardReads eligible other':=by
  unfold actualOldWholeSiteActualBranchAdmission432
  exact and_congr (actualOldPregraphWholeSitePriorInsertAdmitted432 D SLog mult Bset Kset O R l r q u h) ho

end
end Step17Source.Occupied.Marked
