import B7ActualOldOrdinaryNativeWindowCore432
import Step05ActualFirstSelectedGramRowEnergy432

/-! Exact same old selected w and A across two proof clients
whose finite column equality decisions were elaborated differently.
Their numerical Gram and selected row are identical, since the
DecidableEq function is subsingleton. No new A or window fit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualGeneratedSeedGeometry851
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
variable {Seed R:Type}[Fintype Seed][Fintype R]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree
local notation "I0"=>ActualOldOrdinaryActiveCol432 N M L sites r tree

theorem actualOldSelectedGramDecisionInvariant432
    (A:Rows Col R)(d1 d2:DecidableEq Col):
    @fullSelectedGram I0 Col R d1 _ Win A =
      @fullSelectedGram I0 Col R d2 _ Win A:=by
  have he:d1=d2:=by funext a b;exact Subsingleton.elim _ _
  exact congrArg (fun d:DecidableEq Col => @fullSelectedGram I0 Col R d _ Win A) he

theorem actualOldSelectedRowDecisionInvariant432
    (A:Rows Col R)(d1 d2:DecidableEq Col):
    @actualFirstSelectedRowMatrix432 I0 Col R d1 Win A =
      @actualFirstSelectedRowMatrix432 I0 Col R d2 Win A:=by
  have he:d1=d2:=by funext a b;exact Subsingleton.elim _ _
  exact congrArg (fun d:DecidableEq Col => @actualFirstSelectedRowMatrix432 I0 Col R d Win A) he

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldSelectedGramDecisionInvariant432
#print axioms Step17Source.Occupied.Marked.actualOldSelectedRowDecisionInvariant432
