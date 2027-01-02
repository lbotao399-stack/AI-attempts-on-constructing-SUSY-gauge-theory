import ActualOldSelectedComponentInheritedRoleProjection432
import Step05ActualFirstMarkedRolePrice432
import ActualFirstNumberedOldAndAssignment432
import ActualFullBankEmptyRead432
import ActualWickAugmentedGasSelection432

/-! Actual auxiliary first occupied old factor on original ordered keys.
Regular thermal E may be exterior, not central. Keep original numbered occurrence order.
No post-Wick Graph/Log or mandatory seed scalar in Old;
Rat is a separate selected ratio. No second divisor. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948
open XuGap.ActualExteriorCoefficientRead851
open scoped Classical BigOperators
variable {N M:ℕ+}{Z Old Seed K S Rat:Type}
  [Fintype Old][DecidableEq Old][DecidableEq Seed][DecidableEq K]
  [DecidableEq S][DecidableEq Rat]
variable (Graph Log:ActualHeldPathFamily Z (Slot M) (Slot M))
local instance : Fintype (ActualPostGraphKey Graph.shape):=by
  letI:∀i j:Slot M,Fintype (Graph.shape.Path i j):=Graph.shape.finite
  infer_instance
local instance : Fintype (ActualClosedScalarKey Log.shape):=by
  letI:∀i:Slot M,Fintype (Log.shape.Path i i):=fun i=>Log.shape.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey Graph.shape):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey Log.shape):=Classical.decEq _
variable (mult:ActualStageExponentKey Graph.shape Log.shape Old→ℕ)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset (S⊕Rat))
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
variable (m n:ℕ)
local notation "MarkedBank"=>actualWickAugmentedBank Bank m
local notation "Aug"=>actualWickAugmentedBank MarkedBank n
variable (members:Finset (ActualSelectedGasKey Aug))(originalOrder:List Key)

/-- Every actual base key is embedded through the two ORIGINAL
geometry augmentations. -/
def actualFirstAuxDoubleBaseKey432(k:Key):ActualSelectedGasKey Aug:=
  actualWickAugmentedOldKey MarkedBank n (actualWickAugmentedOldKey Bank m k)

/-- Actual augmented local original base projection, preserving
global original order. No old unaugmented component index. -/
def actualFirstAuxLocalBaseKeys432:List Key:=by
  classical
  exact originalOrder.filter fun k=>actualFirstAuxDoubleBaseKey432 Graph Log mult Bset Kset O m n k∈members

theorem actualFirstAuxLocalBaseKey_mem432(k:Key)
    (hComplete:∀q:Key,q∈originalOrder):
    k∈actualFirstAuxLocalBaseKeys432 Graph Log mult Bset Kset O m n members originalOrder↔
      actualFirstAuxDoubleBaseKey432 Graph Log mult Bset Kset O m n k∈members:=by
  classical
  simp [actualFirstAuxLocalBaseKeys432,hComplete k]

theorem actualFirstAuxLocalBaseKey_nodup432(hN:originalOrder.Nodup):
    (actualFirstAuxLocalBaseKeys432 Graph Log mult Bset Kset O m n members originalOrder).Nodup:=by
  classical
  exact hN.filter _

local notation "localKeys"=>actualFirstAuxLocalBaseKeys432 Graph Log mult Bset Kset O m n members originalOrder
local notation "roles"=>localKeys.filterMap (actualOldComponentInheritedRole432 Graph.shape Log.shape mult Bset Kset O)
variable (Eval:Z→(Σe:Old,Fin (mult (.inl e)))→InheritedPhysicalExt N)(Sval:Z→S→ℂ)(Kval:Z→K→InheritedPhysicalExt N)

-- Only original optional S is centralized; every numbered E remains exterior.
def actualFirstAuxAugmentedOldScalarOccurrence432(z:Z)
    (r:ActualOldComponentInheritedRole432 (Optional:=S⊕Rat) (K:=K) Graph.shape Log.shape mult):ℂ:=
  match r with
  | .inl _=>1
  | .inr (.inl (.inl s))=>Sval z s
  | _=>1

def actualFirstAuxAugmentedOldResidueOccurrence432(z:Z)
    (r:ActualOldComponentInheritedRole432 (Optional:=S⊕Rat) (K:=K) Graph.shape Log.shape mult):InheritedPhysicalExt N:=
  match r with
  | .inl e=>Eval z e
  | .inr (.inr k)=>Kval z k
  | _=>1

def actualFirstAuxAugmentedOldFactorAlpha432(z:Z):ℂ:=
  (roles.map (actualFirstAuxAugmentedOldScalarOccurrence432 Graph Log mult Sval z)).prod

def actualFirstAuxAugmentedOldFactorFlist432(z:Z):List (InheritedPhysicalExt N):=
  roles.filterMap fun r=>match r with
    | .inl e=>some (Eval z e)
    | .inr (.inr k)=>some (Kval z k)
    | _=>none

def actualFirstAuxAugmentedOldFactorWhole432(z:Z):InheritedPhysicalExt N:=
  (roles.map (fun r=>actualFirstAuxAugmentedOldScalarOccurrence432 Graph Log mult Sval z r •
      actualFirstAuxAugmentedOldResidueOccurrence432 Graph Log mult Eval Kval z r)).prod

/-- Full original selected component order, including unit
roles skipped by Old. This is an explicit role replacement,
not an assumed equality to an absent historical alias. -/
def actualFirstAuxAugmentedOldFullSelectedOccurrence432(z:Z)(i:Key):InheritedPhysicalExt N:=
  match actualOldComponentInheritedRole432 Graph.shape Log.shape mult Bset Kset O i with
  | none=>1
  | some r=>actualFirstAuxAugmentedOldScalarOccurrence432 Graph Log mult Sval z r •
      actualFirstAuxAugmentedOldResidueOccurrence432 Graph Log mult Eval Kval z r

theorem actualFirstAuxAugmentedOldFullSelectedProduct432(z:Z):
    (localKeys.map (actualFirstAuxAugmentedOldFullSelectedOccurrence432 Graph Log mult Bset Kset O Eval Sval Kval z)).prod=
      actualFirstAuxAugmentedOldFactorWhole432 Graph Log mult Bset Kset O m n members originalOrder Eval Sval Kval z:=by
  unfold actualFirstAuxAugmentedOldFactorWhole432
  generalize localKeys=l
  induction l with
  | nil=>rfl
  | cons i l ih=>
    cases h:actualOldComponentInheritedRole432 Graph.shape Log.shape mult Bset Kset O i <;>
      simp [actualFirstAuxAugmentedOldFullSelectedOccurrence432,h,ih]

private theorem firstAuxAugmentedOldCentralProduct432 (l:List (ℂ×InheritedPhysicalExt N)):
    (l.map fun p=>p.1 • p.2).prod=(l.map Prod.fst).prod • (l.map Prod.snd).prod:=by
  induction l with
  | nil=>simp
  | cons p l ih=>
    simp only [List.map_cons,List.prod_cons,ih]
    exact smul_mul_smul_comm _ _ _ _

theorem actualFirstAuxAugmentedOldResidueFilter432(z:Z)
    (l:List (ActualOldComponentInheritedRole432 (Optional:=S⊕Rat) (K:=K) Graph.shape Log.shape mult)):
    (l.map (actualFirstAuxAugmentedOldResidueOccurrence432 Graph Log mult Eval Kval z)).prod=
      (l.filterMap (fun r=>match r with
        | .inl e=>some (Eval z e)
        | .inr (.inr k)=>some (Kval z k)
        | _=>none)).prod:=by
  induction l with
  | nil=>rfl
  | cons r l ih=>
    rcases r with e|(s|k) <;> simp [actualFirstAuxAugmentedOldResidueOccurrence432,ih]

/-- Exact original ordered Old: central optional scalars commute through
the exterior factors, but no two E/K factors are reordered. -/
theorem actualFirstAuxAugmentedOldFactorWhole_eq432(z:Z):
    actualFirstAuxAugmentedOldFactorWhole432 Graph Log mult Bset Kset O m n members originalOrder Eval Sval Kval z=
      actualFirstAuxAugmentedOldFactorAlpha432 Graph Log mult Bset Kset O m n members originalOrder Sval z •
        (actualFirstAuxAugmentedOldFactorFlist432 Graph Log mult Bset Kset O m n members originalOrder Eval Kval z).prod:=by
  unfold actualFirstAuxAugmentedOldFactorWhole432 actualFirstAuxAugmentedOldFactorAlpha432 actualFirstAuxAugmentedOldFactorFlist432
  have h:=firstAuxAugmentedOldCentralProduct432 (N:=N)
    (roles.map (fun r=>(actualFirstAuxAugmentedOldScalarOccurrence432 Graph Log mult Sval z r,
      actualFirstAuxAugmentedOldResidueOccurrence432 Graph Log mult Eval Kval z r)))
  simp only [List.map_map,Function.comp_def] at h
  rw [h,actualFirstAuxAugmentedOldResidueFilter432]

/-- Every actual auxiliary numbered old basis factor retains
its literal original physical key. At FIRST entry all incoming
E/K/optional factors have empty inherited external subset;
the raw external marks are separate on the left. -/
def actualFirstAuxNumberedOldFactorList432 {Mark:Type}[DecidableEq Mark](z:Z):
    List (Key×(Finset Mark→InheritedPhysicalExt N)):=by
  classical
  exact localKeys.filterMap fun k=>
    match actualOldComponentInheritedRole432 Graph.shape Log.shape mult Bset Kset O k with
    | some (.inl e)=>some (k,fun I=>if I=∅ then Eval z e else 0)
    | some (.inr (.inl (.inl s)))=>some (k,fun I=>if I=∅ then Sval z s • 1 else 0)
    | some (.inr (.inr a))=>some (k,fun I=>if I=∅ then Kval z a else 0)
    | _=>none

/-- Whole original first empty-external old factor, with the
same literal numbered origin list. Rat/B/post are not added
as fake unit source origins. -/
theorem actualFirstAuxNumberedOldEmptyProduct432 {Mark:Type}[DecidableEq Mark](z:Z):
    ((actualFirstAuxNumberedOldFactorList432 Graph Log mult Bset Kset O m n members originalOrder
      Eval Sval Kval (Mark:=Mark) z).map (fun p=>p.2 ∅)).prod=
      actualFirstAuxAugmentedOldFactorWhole432 Graph Log mult Bset Kset O m n members originalOrder Eval Sval Kval z:=by
  rw [←actualFirstAuxAugmentedOldFullSelectedProduct432]
  unfold actualFirstAuxNumberedOldFactorList432
  generalize localKeys=l
  induction l with
  | nil=>rfl
  | cons k l ih=>
    cases hr:actualOldComponentInheritedRole432 Graph.shape Log.shape mult Bset Kset O k with
    | none=>simp [hr,actualFirstAuxAugmentedOldFullSelectedOccurrence432,ih]
    | some r=>
      rcases r with e|(o|a)
      · simp [hr,actualFirstAuxAugmentedOldFullSelectedOccurrence432,
          actualFirstAuxAugmentedOldScalarOccurrence432,actualFirstAuxAugmentedOldResidueOccurrence432,ih]
      · cases o <;> simp [hr,actualFirstAuxAugmentedOldFullSelectedOccurrence432,
          actualFirstAuxAugmentedOldScalarOccurrence432,actualFirstAuxAugmentedOldResidueOccurrence432,ih]
      · simp [hr,actualFirstAuxAugmentedOldFullSelectedOccurrence432,
          actualFirstAuxAugmentedOldScalarOccurrence432,actualFirstAuxAugmentedOldResidueOccurrence432,ih]

end Step17Source.Occupied.Marked
