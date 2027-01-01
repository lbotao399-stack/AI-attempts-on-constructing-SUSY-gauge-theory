import ActualFirstHeldRatioRole432
import Mathlib.Tactic

/-! Optional-empty local component has no selected ratio position,
even when other global components contain ratio labels. This keeps
the actual original Gaussian base; no physical denominator erased. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948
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
local notation "Γ" => ActualFirstRatioPosition432 Graph Log mult L cutN Bset Kset O read c

theorem actualFirstLocalNoRatio432
    (hNoRatio:∀i∈c.1,∀r:Rat,i.1≠Sum.inr (Sum.inr (Sum.inl (Sum.inr r)))):
    IsEmpty Γ := by
  constructor
  intro γ
  let i:=actualOldComponentKey N M L cutN mult Bset Kset O read c γ.1
  have hi:i∈c.1:=actualOldComponentKey_mem N M L cutN mult Bset Kset O read c γ.1
  have htag:=actualFirstRatioAt_key432 Graph Log mult L cutN Bset Kset O read c γ
  exact hNoRatio i hi _ htag

theorem actualFirstLocalNoRatioProduct432 (ratio:Rat→Z→ℂ)(z:Z)
    (hNoRatio:∀i∈c.1,∀r:Rat,i.1≠Sum.inr (Sum.inr (Sum.inl (Sum.inr r)))):
    (∏γ:Γ,actualFirstHeldRatio432 Graph Log mult L cutN Bset Kset O read c ratio γ z)=1 := by
  classical
  letI:IsEmpty Γ:=actualFirstLocalNoRatio432 Graph Log mult L cutN Bset Kset O read c hNoRatio
  simp

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstLocalNoRatio432
#print axioms Step17Source.Occupied.Marked.actualFirstLocalNoRatioProduct432
