import ActualOldSelectedComponentInheritedRoleProjection432
import Step05ActualFirstMarkedRolePrice432
import ActualFirstNumberedOldAndAssignment432
import ActualFullBankEmptyRead432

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
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset (S⊕Rat))
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)
variable (Q:ActualOldOrderedComponentKeys432 Graph.shape Log.shape mult Bset Kset O N M L cutN read c)
-- Use the original role type via the actual projected ordered list.
local notation "roles" => actualOldComponentInheritedRoles432 Graph.shape Log.shape mult Bset Kset O N M L cutN read c Q
variable (Eval:Z→(Σe:Old,Fin (mult (.inl e)))→InheritedPhysicalExt N)(Sval:Z→S→ℂ)(Kval:Z→K→InheritedPhysicalExt N)

-- Only original optional S is centralized; every numbered E remains exterior.
def actualFirstAuxOldScalarOccurrence432(z:Z)
    (r:ActualOldComponentInheritedRole432 (Optional:=S⊕Rat) (K:=K) Graph.shape Log.shape mult):ℂ:=
  match r with
  | .inl _=>1
  | .inr (.inl (.inl s))=>Sval z s
  | _=>1

def actualFirstAuxOldResidueOccurrence432(z:Z)
    (r:ActualOldComponentInheritedRole432 (Optional:=S⊕Rat) (K:=K) Graph.shape Log.shape mult):InheritedPhysicalExt N:=
  match r with
  | .inl e=>Eval z e
  | .inr (.inr k)=>Kval z k
  | _=>1

def actualFirstAuxOldFactorAlpha432(z:Z):ℂ:=
  (roles.map (actualFirstAuxOldScalarOccurrence432 Graph Log mult Sval z)).prod

def actualFirstAuxOldFactorFlist432(z:Z):List (InheritedPhysicalExt N):=
  roles.filterMap fun r=>match r with
    | .inl e=>some (Eval z e)
    | .inr (.inr k)=>some (Kval z k)
    | _=>none

def actualFirstAuxOldFactorWhole432(z:Z):InheritedPhysicalExt N:=
  (roles.map (fun r=>actualFirstAuxOldScalarOccurrence432 Graph Log mult Sval z r •
      actualFirstAuxOldResidueOccurrence432 Graph Log mult Eval Kval z r)).prod

/-- Full original selected component order, including unit
roles skipped by Old. This is an explicit role replacement,
not an assumed equality to an absent historical alias. -/
def actualFirstAuxOldFullSelectedOccurrence432(z:Z)(i:Key):InheritedPhysicalExt N:=
  match actualOldComponentInheritedRole432 Graph.shape Log.shape mult Bset Kset O i with
  | none=>1
  | some r=>actualFirstAuxOldScalarOccurrence432 Graph Log mult Sval z r •
      actualFirstAuxOldResidueOccurrence432 Graph Log mult Eval Kval z r

theorem actualFirstAuxOldFullSelectedProduct432(z:Z):
    (Q.keys.map (actualFirstAuxOldFullSelectedOccurrence432 Graph Log mult Bset Kset O Eval Sval Kval z)).prod=
      actualFirstAuxOldFactorWhole432 Graph Log mult L cutN Bset Kset O read c Q Eval Sval Kval z:=by
  unfold actualFirstAuxOldFactorWhole432 actualOldComponentInheritedRoles432
  generalize Q.keys=l
  induction l with
  | nil=>rfl
  | cons i l ih=>
    cases h:actualOldComponentInheritedRole432 Graph.shape Log.shape mult Bset Kset O i <;>
      simp [actualFirstAuxOldFullSelectedOccurrence432,h,ih]

private theorem firstAuxOldCentralProduct432 (l:List (ℂ×InheritedPhysicalExt N)):
    (l.map fun p=>p.1 • p.2).prod=(l.map Prod.fst).prod • (l.map Prod.snd).prod:=by
  induction l with
  | nil=>simp
  | cons p l ih=>
    simp only [List.map_cons,List.prod_cons,ih]
    exact smul_mul_smul_comm _ _ _ _

theorem actualFirstAuxOldResidueFilter432(z:Z)
    (l:List (ActualOldComponentInheritedRole432 (Optional:=S⊕Rat) (K:=K) Graph.shape Log.shape mult)):
    (l.map (actualFirstAuxOldResidueOccurrence432 Graph Log mult Eval Kval z)).prod=
      (l.filterMap (fun r=>match r with
        | .inl e=>some (Eval z e)
        | .inr (.inr k)=>some (Kval z k)
        | _=>none)).prod:=by
  induction l with
  | nil=>rfl
  | cons r l ih=>
    rcases r with e|(s|k) <;> simp [actualFirstAuxOldResidueOccurrence432,ih]

/-- Exact original ordered Old: central optional scalars commute through
the exterior factors, but no two E/K factors are reordered. -/
theorem actualFirstAuxOldFactorWhole_eq432(z:Z):
    actualFirstAuxOldFactorWhole432 Graph Log mult L cutN Bset Kset O read c Q Eval Sval Kval z=
      actualFirstAuxOldFactorAlpha432 Graph Log mult L cutN Bset Kset O read c Q Sval z •
        (actualFirstAuxOldFactorFlist432 Graph Log mult L cutN Bset Kset O read c Q Eval Kval z).prod:=by
  unfold actualFirstAuxOldFactorWhole432 actualFirstAuxOldFactorAlpha432 actualFirstAuxOldFactorFlist432
  have h:=firstAuxOldCentralProduct432 (N:=N)
    (roles.map (fun r=>(actualFirstAuxOldScalarOccurrence432 Graph Log mult Sval z r,
      actualFirstAuxOldResidueOccurrence432 Graph Log mult Eval Kval z r)))
  simp only [List.map_map,Function.comp_def] at h
  rw [h,actualFirstAuxOldResidueFilter432]

end Step17Source.Occupied.Marked
