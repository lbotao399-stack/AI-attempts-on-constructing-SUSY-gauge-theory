import ActualOldProvenanceOwnerGasKey432
import B7ActualOldWholeSiteAllPriorOwnersAdmitted432

/-! Literal full prior guard owner roster from original
selected gas keys BEFORE graph, independent of the chosen
exterior basis and geometric surviving legs. Current O and
post graph/scalar, mandatory B, are not inherited E/K
owner tests; retain their own original branch registry.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948
noncomputable section
variable {G E Seed K Optional:Type}[Fintype G][DecidableEq G]
  [Fintype E][DecidableEq E][DecidableEq Seed][DecidableEq K][DecidableEq Optional]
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
local notation "Role"=>ActualOldComponentInheritedRole432 D SLog mult

def actualOldIsPriorGuardRole432:Role→Bool
  | .inl _=>true
  | .inr (.inr _)=>true
  | .inr (.inl _)=>false

def actualOldIsPriorGuardKey432(k:Key):Bool:=
  match actualOldComponentInheritedRole432 D SLog mult Bset Kset O k with
  | none=>false
  | some r=>actualOldIsPriorGuardRole432 D SLog mult r

def actualOldPregraphPriorGuardOwnerRoster432(keys:List Key):Finset Key:=
  keys.toFinset.filter (fun k=>actualOldIsPriorGuardKey432 D SLog mult Bset Kset O k=true)

theorem actualOldPregraphPriorGuardOwnerRoster_mem432(keys:List Key)(k:Key):
    k∈actualOldPregraphPriorGuardOwnerRoster432 D SLog mult Bset Kset O keys↔
    k∈keys∧( (∃e,actualOldComponentInheritedRole432 D SLog mult Bset Kset O k=some (.inl e)) ∨
      (∃k0:K,actualOldComponentInheritedRole432 D SLog mult Bset Kset O k=some (.inr (.inr k0)))):=by
  classical
  unfold actualOldPregraphPriorGuardOwnerRoster432
  rw [Finset.mem_filter,List.mem_toFinset]
  cases h:actualOldComponentInheritedRole432 D SLog mult Bset Kset O k with
  | none=>simp [actualOldIsPriorGuardKey432,h]
  | some r=>
    rcases r with e|(u|k)
    · simp [actualOldIsPriorGuardKey432,actualOldIsPriorGuardRole432,h]
    · simp [actualOldIsPriorGuardKey432,actualOldIsPriorGuardRole432,h]
    · simp [actualOldIsPriorGuardKey432,actualOldIsPriorGuardRole432,h]

/-- Pure current optional role cannot enter inherited E/K
guard roster even though its key remains in actual graph. -/
theorem actualOldOptionalNotPriorGuard432(keys:List Key)(k:Key)(u:Optional)
    (h:actualOldComponentInheritedRole432 D SLog mult Bset Kset O k=some (.inr (.inl u))):
    k∉actualOldPregraphPriorGuardOwnerRoster432 D SLog mult Bset Kset O keys:=by
  simp [actualOldPregraphPriorGuardOwnerRoster432,actualOldIsPriorGuardKey432,
    actualOldIsPriorGuardRole432,h]

theorem actualOldPriorGuardNonRoleInsert432(l r:List Key)(k:Key)(u:Optional)
    (h:actualOldComponentInheritedRole432 D SLog mult Bset Kset O k=some (.inr (.inl u))):
    actualOldPregraphPriorGuardOwnerRoster432 D SLog mult Bset Kset O (l++k::r)=
    actualOldPregraphPriorGuardOwnerRoster432 D SLog mult Bset Kset O (l++r):=by
  classical
  ext j
  simp only [actualOldPregraphPriorGuardOwnerRoster432,Finset.mem_filter,
    List.mem_toFinset,List.mem_append,List.mem_cons]
  by_cases he:j=k
  · subst j
    simp [actualOldIsPriorGuardKey432,actualOldIsPriorGuardRole432,h]
  · simp [he]

variable {N M:ℕ+}{Leg OPath PPath Read:Type}[Fintype Leg][DecidableEq Leg]
variable (R:ActualOldWholeSiteTensorRecord432 N.val M.val Leg Key OPath PPath Read)

def actualOldPregraphWholeSiteAllPriorOwners432(keys:List Key):
    ActualOldWholeSiteAllPriorOwners432 R where
  prior:=actualOldPregraphPriorGuardOwnerRoster432 D SLog mult Bset Kset O keys

/-- Complete inherited owner admission after literal prior
roster construction, preserving actual comparison leg guards.
Original guard predicate of R not manufactured here. -/
theorem actualOldPregraphWholeSitePriorInsertAdmitted432(l r:List Key)(k:Key)(u:Optional)
    (h:actualOldComponentInheritedRole432 D SLog mult Bset Kset O k=some (.inr (.inl u))):
    (actualOldPregraphWholeSiteAllPriorOwners432 D SLog mult Bset Kset O R (l++k::r)).admitted↔
    (actualOldPregraphWholeSiteAllPriorOwners432 D SLog mult Bset Kset O R (l++r)).admitted:=by
  unfold ActualOldWholeSiteAllPriorOwners432.admitted actualOldPregraphWholeSiteAllPriorOwners432
  rw [actualOldPriorGuardNonRoleInsert432 D SLog mult Bset Kset O l r k u h]

end
end Step17Source.Occupied.Marked
