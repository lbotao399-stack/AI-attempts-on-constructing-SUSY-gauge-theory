import ActualFirstOldComponentRadius432

/-! Exact regular first old scalar-only role on literal no-K
component. Actual held α keeps all numbered E/optional S entries;
pure ratio and post-Wick Graph/Log remain their original roles.
No inference of residue unit from no-B alone. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948 XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
variable {Z:Type}{N M:ℕ+}
variable (Graph Log:ActualHeldPathFamily Z (Slot M) (Slot M))
variable {Old Seed K S Rat:Type}[Fintype Old][DecidableEq Old]
  [DecidableEq Seed][DecidableEq K][DecidableEq S][DecidableEq Rat]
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
variable (oldScalar:Z→Old→ℂ)(startup:Z→K→InheritedPhysicalExt N)(optionalScalar:Z→S→ℂ)

theorem actualFirstHeldOldNoKRadiusDelta432 (z w:Z)(r:ℝ)
    (hZ:actualFirstHeldOldResidue432 Graph Log mult L cutN Bset Kset O read c startup z=1)
    (hW:actualFirstHeldOldResidue432 Graph Log mult L cutN Bset Kset O read c startup w=1):
    actualInputExteriorRadius r
      (actualFirstHeldUnmarkedOld432 Graph Log mult L cutN Bset Kset O read c oldScalar startup optionalScalar z-
      actualFirstHeldUnmarkedOld432 Graph Log mult L cutN Bset Kset O read c oldScalar startup optionalScalar w)=
    ‖actualFirstHeldOldGuardScalar432 Graph Log mult L cutN Bset Kset O read c oldScalar optionalScalar z-
      actualFirstHeldOldGuardScalar432 Graph Log mult L cutN Bset Kset O read c oldScalar optionalScalar w‖:=by
  rw [actualFirstHeldUnmarkedOld_factor432 Graph Log mult L cutN Bset Kset O read c oldScalar startup optionalScalar z,
      actualFirstHeldUnmarkedOld_factor432 Graph Log mult L cutN Bset Kset O read c oldScalar startup optionalScalar w,
      hZ,hW,←sub_smul,actualInputExteriorRadius_smul432,actualInputExteriorRadius_one432,mul_one]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstHeldOldNoKRadiusDelta432
