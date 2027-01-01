import ActualLemma11ComplexConnectedFlaggedRestore432

/-! Exact original actual regular ordered tuple geometry under
local completed activity sublabel compression. Original tracked
source packet203 native-drafts/ActualLemma11ComplexConnectedFlaggedRestore432
blob 3da904c4949fa5e63936d14c517b878478e5c87d.
Same X and D receipts, not numerical equality; tuple positions
and repeated labels retained. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
variable {Site Label Label':Type}[DecidableEq Site]
  [Fintype Label][DecidableEq Label][Fintype Label'][DecidableEq Label']
variable (Γ:Label→ActualIntegratedGasRecord (Site:=Site))
variable (Δ:Label'→ActualIntegratedGasRecord (Site:=Site))
variable (p:Label→Label')
variable (hX:∀l,(Γ l).X=(Δ(p l)).X)(hD:∀l,(Γ l).D=(Δ(p l)).D)

def actualOldRegularLabelProjection432(l:ActualRegularGasLabel Γ):ActualRegularGasLabel Δ:=
  ⟨p l.val, (hD l.val).symm.trans l.property⟩

def actualOldRegularTupleProjection432 {H:ℕ}(a:ActualRegularOrderedTuple Γ H):
    ActualRegularOrderedTuple Δ H:=
  ⟨a.1,fun i=>actualOldRegularLabelProjection432 Γ Δ p hD (a.2 i)⟩

theorem actualOldRegularTupleProjectionSupport432 {H:ℕ}(a:ActualRegularOrderedTuple Γ H):
    actualRegularTupleSupport Γ a=
      actualRegularTupleSupport Δ (actualOldRegularTupleProjection432 Γ Δ p hD a):=by
  unfold actualRegularTupleSupport
  simp [actualOldRegularTupleProjection432,actualOldRegularLabelProjection432,hX]

theorem actualOldRegularTupleProjectionEdges432 {H:ℕ}(a:ActualRegularOrderedTuple Γ H):
    actualRegularTupleEdges Γ a=
      actualRegularTupleEdges Δ (actualOldRegularTupleProjection432 Γ Δ p hD a):=by
  classical
  unfold actualRegularTupleEdges
  simp [actualOldRegularTupleProjection432,actualOldRegularLabelProjection432,hX]

theorem actualOldRegularTupleProjectionUrsell432 {H:ℕ}(a:ActualRegularOrderedTuple Γ H):
    actualRegularTupleUrsell Γ a=
      actualRegularTupleUrsell Δ (actualOldRegularTupleProjection432 Γ Δ p hD a):=by
  classical
  unfold actualRegularTupleUrsell
  rw [actualOldRegularTupleProjectionEdges432 Γ Δ p hX hD a]
  rfl

end
end Step17Source.Occupied.Marked
