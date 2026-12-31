import ActualFirstPhysicalThreeListRebind432
import ActualFirstHeldRatioRole432
import Mathlib.Tactic

/-! On a truly isolated geometric route in the reindexed actual
chronological bank every selected numerical old/graph/log role is
unit, and no numbered exponent occurs. The route's actual raw W
is retained separately. This is not a new physical activity. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948
open scoped BigOperators
variable {N M:ℕ+}
variable (Graph Log:PathMatrix (Slot M) (Slot M))
variable {Old Seed K S Rat:Type*}[Fintype Old][DecidableEq Old]
  [DecidableEq Seed][DecidableEq K][DecidableEq S][DecidableEq Rat]
variable (n:ℕ)
local instance : Fintype (ActualPostGraphKey Graph):=by
  letI:∀i j:Slot M,Fintype (Graph.Path i j):=Graph.finite
  infer_instance
local instance : Fintype (ActualClosedScalarKey Log):=by
  letI:∀i:Slot M,Fintype (Log.Path i i):=fun i=>Log.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey Graph):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey Log):=Classical.decEq _
variable (mult:ActualStageExponentKey Graph Log Old→ℕ)
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset ((S⊕Fin n)⊕Rat))
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)
local notation "Pos" => ActualOldComponentPosition N M L cutN mult Bset Kset O read c
local notation "key" => actualOldComponentKey N M L cutN mult Bset Kset O read c

def actualRoutedScalar432 (oldScalar:S→ℂ): S⊕Fin n→ℂ :=
  Sum.elim oldScalar (fun _=>1)

variable (hOnlyRoute:∀i∈c.1,∃r:Fin n,i.1=.inr (.inr (.inl (.inl (.inr r)))))

theorem actualIsolatedRouteOldUnit432 (old:Old→InheritedPhysicalExt N)
    (startup:K→InheritedPhysicalExt N)(scalar:S→ℂ)(i:Pos):
    actualFirstUnmarkedOldOccurrenceValue432 Graph Log mult Bset Kset O
      old startup (actualRoutedScalar432 n scalar) (key i)=1 := by
  obtain ⟨r,hr⟩:=hOnlyRoute (key i)
    (actualOldComponentKey_mem N M L cutN mult Bset Kset O read c i)
  simp [actualFirstUnmarkedOldOccurrenceValue432,hr,actualRoutedScalar432]

theorem actualIsolatedRouteOldProductUnit432
    (old:Old→InheritedPhysicalExt N)(startup:K→InheritedPhysicalExt N)(scalar:S→ℂ):
    actualFirstUnmarkedPhysicalOld432 Graph Log mult L cutN Bset Kset O read c
      old startup (actualRoutedScalar432 n scalar)=1 := by
  unfold actualFirstUnmarkedPhysicalOld432
  simp_rw [actualIsolatedRouteOldUnit432 Graph Log n mult L cutN Bset Kset O read c hOnlyRoute
    old startup scalar]
  simp

theorem actualIsolatedRoutePostWickUnit432 (h:ℝ):
    actualLocalPostWickProduct Graph Log mult N M L cutN Bset Kset O read c h=1 := by
  have hkey:∀i:Pos,actualSelectedPostWickOccurrence Graph Log mult Bset Kset O h (key i)=1:=by
    intro i
    obtain ⟨r,hr⟩:=hOnlyRoute (key i)
      (actualOldComponentKey_mem N M L cutN mult Bset Kset O read c i)
    simp [actualSelectedPostWickOccurrence,hr]
  unfold actualLocalPostWickProduct
  simp_rw [hkey]
  simp

theorem actualIsolatedRouteExponentCountZero432 (e:ActualStageExponentKey Graph Log Old):
    actualIncomingCountAt N M L cutN mult Bset Kset O read e c=0 := by
  classical
  unfold actualIncomingCountAt
  have hf:(Finset.univ.filter (fun i:Fin(mult e)=>
    actualPhysicalComponentOf N M L cutN Bank read
      (actualIncomingCopyKey mult Bset Kset O e i)=c))=∅:=by
    ext i
    constructor
    · intro hi
      have heq:actualPhysicalComponentOf N M L cutN Bank read
          (actualIncomingCopyKey mult Bset Kset O e i)=c:=(Finset.mem_filter.mp hi).2
      have hm:actualIncomingCopyKey mult Bset Kset O e i∈c.1:=by
        rw [←heq]
        exact actualSelectedGasComponent_self N M L cutN Bank read _
      obtain ⟨r,hr⟩:=hOnlyRoute _ hm
      simp [actualIncomingCopyKey] at hr
    · simp
  rw [hf,Finset.card_empty]

theorem actualIsolatedRouteDivisorUnit432 :
    actualLocalFirstExponentDivisor Graph Log mult N M L cutN Bset Kset O read c=1 := by
  rw [actualLocalFirstExponentDivisor_exact]
  simp [actualIsolatedRouteExponentCountZero432 Graph Log n mult L cutN Bset Kset O read c hOnlyRoute]

theorem actualIsolatedRoutePostCoefficientExact432 (h:ℝ)(W:GraphExt (Slot M)):
    actualLocalPostWickCoefficient Graph Log mult N M L cutN Bset Kset O read c h W=W := by
  unfold actualLocalPostWickCoefficient
  rw [actualIsolatedRouteDivisorUnit432 Graph Log n mult L cutN Bset Kset O read c hOnlyRoute,
    actualIsolatedRoutePostWickUnit432 Graph Log n mult L cutN Bset Kset O read c hOnlyRoute h]
  simp

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualIsolatedRouteOldProductUnit432
#print axioms Step17Source.Occupied.Marked.actualIsolatedRoutePostCoefficientExact432
