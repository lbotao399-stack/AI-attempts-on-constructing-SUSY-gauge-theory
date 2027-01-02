import ActualOldSelectedComponentInheritedRoleProjection432
import Step05ActualFirstMarkedRolePrice432

/-! First occupied old factor on original ordered keys.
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
variable (E:Z→Old→ℂ)(Sval:Z→S→ℂ)(Kval:Z→K→InheritedPhysicalExt N)

-- Scalar for each occurrence, keeping all numbered copies.
def actualFirstOldScalarOccurrence432(z:Z)
    (r:ActualOldComponentInheritedRole432 (Optional:=S⊕Rat) (K:=K) Graph.shape Log.shape mult):ℂ:=
  match r with
  | .inl e=>E z e.1
  | .inr (.inl (.inl s))=>Sval z s
  | _=>1

def actualFirstOldResidueOccurrence432(z:Z)
    (r:ActualOldComponentInheritedRole432 (Optional:=S⊕Rat) (K:=K) Graph.shape Log.shape mult):InheritedPhysicalExt N:=
  match r with
  | .inr (.inr k)=>Kval z k
  | _=>1

def actualFirstOldFactorAlpha432(z:Z):ℂ:=
  (roles.map (actualFirstOldScalarOccurrence432 Graph Log mult E Sval z)).prod

def actualFirstOldFactorKlist432(z:Z):List (InheritedPhysicalExt N):=
  (actualOldComponentFinalKCopies432 Graph.shape Log.shape mult Bset Kset O N M L cutN read c Q).map (Kval z)

def actualFirstOldFactorWhole432(z:Z):InheritedPhysicalExt N:=
  (roles.map (fun r=>actualFirstOldScalarOccurrence432 Graph Log mult E Sval z r •
      actualFirstOldResidueOccurrence432 Graph Log mult Kval z r)).prod

/-- Full original selected component order, including unit
roles skipped by Old. This is an explicit role replacement,
not an assumed equality to an absent historical alias. -/
def actualFirstOldFullSelectedOccurrence432(z:Z)(i:Key):InheritedPhysicalExt N:=
  match actualOldComponentInheritedRole432 Graph.shape Log.shape mult Bset Kset O i with
  | none=>1
  | some r=>actualFirstOldScalarOccurrence432 Graph Log mult E Sval z r •
      actualFirstOldResidueOccurrence432 Graph Log mult Kval z r

theorem actualFirstOldFullSelectedProduct432(z:Z):
    (Q.keys.map (actualFirstOldFullSelectedOccurrence432 Graph Log mult Bset Kset O E Sval Kval z)).prod=
      actualFirstOldFactorWhole432 Graph Log mult L cutN Bset Kset O read c Q E Sval Kval z:=by
  unfold actualFirstOldFactorWhole432 actualOldComponentInheritedRoles432
  generalize Q.keys=l
  induction l with
  | nil=>rfl
  | cons i l ih=>
    cases h:actualOldComponentInheritedRole432 Graph.shape Log.shape mult Bset Kset O i <;>
      simp [actualFirstOldFullSelectedOccurrence432,h,ih]

private theorem firstOldCentralProduct432 (l:List (ℂ×InheritedPhysicalExt N)):
    (l.map fun p=>p.1 • p.2).prod=(l.map Prod.fst).prod • (l.map Prod.snd).prod:=by
  induction l with
  | nil=>simp
  | cons p l ih=>
    simp only [List.map_cons,List.prod_cons,ih]
    exact smul_mul_smul_comm _ _ _ _

theorem actualFirstOldResidueFilter432(z:Z)
    (l:List (ActualOldComponentInheritedRole432 (Optional:=S⊕Rat) (K:=K) Graph.shape Log.shape mult)):
    (l.map (actualFirstOldResidueOccurrence432 Graph Log mult Kval z)).prod=
      ((l.filterMap (fun r=>match r with
        | .inr (.inr k)=>some k
        | _=>none)).map (Kval z)).prod:=by
  induction l with
  | nil=>rfl
  | cons r l ih=>
    rcases r with e|(s|k) <;> simp [actualFirstOldResidueOccurrence432,ih]

/-- Exact original ordered Old: central scalars commute through
the exterior factors, but no two K factors are reordered. -/
theorem actualFirstOldFactorWhole_eq432(z:Z):
    actualFirstOldFactorWhole432 Graph Log mult L cutN Bset Kset O read c Q E Sval Kval z=
      actualFirstOldFactorAlpha432 Graph Log mult L cutN Bset Kset O read c Q E Sval z •
        (actualFirstOldFactorKlist432 Graph Log mult L cutN Bset Kset O read c Q Kval z).prod:=by
  unfold actualFirstOldFactorWhole432 actualFirstOldFactorAlpha432 actualFirstOldFactorKlist432
    actualOldComponentFinalKCopies432
  have h:=firstOldCentralProduct432 (N:=N)
    (roles.map (fun r=>(actualFirstOldScalarOccurrence432 Graph Log mult E Sval z r,
      actualFirstOldResidueOccurrence432 Graph Log mult Kval z r)))
  simp only [List.map_map,Function.comp_def] at h
  rw [h,actualFirstOldResidueFilter432]

end Step17Source.Occupied.Marked
