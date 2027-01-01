import ActualOldFullRegularCompleteTupleSum432

/-! Original actual marked-input OCCURRENCE count on regular
ordered tuples is preserved by genuine completed-label fiber
compression. Nonlinear threshold remains ≥2 literal input
occurrences, never inferred from external mark cardinal or
from nonzero empty coefficient. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
variable {Site ExtLabel Out Label Label':Type}[DecidableEq Site]
  [LinearOrder ExtLabel][Fintype ExtLabel][LinearOrder Out][Fintype Out]
  [Fintype Label][DecidableEq Label][Fintype Label'][DecidableEq Label']
local notation "Activity"=>ActualIntegratedFullActivity (Site:=Site)(ExtLabel:=ExtLabel)(Out:=Out)
variable (Γ:Label→Activity)(Δ:Label'→Activity)(odd:ExtLabel→Bool)
variable (p:Label→Label')
variable (hX:∀l,(Γ l).X=(Δ(p l)).X)(hD:∀l,(Γ l).D=(Δ(p l)).D)
variable (hMark:∀l,(Γ l).markedInput=(Δ(p l)).markedInput)
local notation "G0"=>actualFullActivityShape Γ
local notation "G1"=>actualFullActivityShape Δ
local notation "T" l=>ActualOldRegularLabelFiber432 G0 G1 p hD l
local instance (l:ActualRegularGasLabel G1):Fintype (T l):=Fintype.ofFinite _
variable (hVal:∀l:ActualRegularGasLabel G1,
  (Δ l.val).value=∑t:T l,(Γ t.val.val).value)

theorem actualOldFullRegularMarkCountProjection432{H:ℕ}(a:ActualFullRegularTuple Γ H):
    actualFullRegularMarkCount Γ a=
      actualFullRegularMarkCount Δ (actualOldRegularTupleProjection432 G0 G1 p hD a):=by
  unfold actualFullRegularMarkCount
  simp [actualOldRegularTupleProjection432,actualOldRegularLabelProjection432,hMark]

theorem actualOldFullRegularMarkCountLift432{H:ℕ}(a:ActualFullRegularTuple Δ H)
    (f:∀i:Fin a.1.val,T (a.2 i)):
    actualFullRegularMarkCount Γ (actualOldRegularTupleLift432 G0 G1 p hD a f)=
      actualFullRegularMarkCount Δ a:=by
  rw [actualOldFullRegularMarkCountProjection432 Γ Δ p hD hMark,
    actualOldRegularTupleLiftProjection432]

theorem actualOldFullNonlinearRegularTupleFiber432{H:ℕ}(a:ActualFullRegularTuple Δ H)
    (I:Finset ExtLabel):
    actualFullNonlinearRegular Δ odd a I=
      ∑f:∀i:Fin a.1.val,T(a.2 i),actualFullNonlinearRegular Γ odd
        (actualOldRegularTupleLift432 G0 G1 p hD a f) I:=by
  classical
  unfold actualFullNonlinearRegular
  simp_rw [actualOldFullRegularMarkCountLift432 Γ Δ p hD hMark a]
  by_cases h:2≤actualFullRegularMarkCount Δ a
  · simp only [h,if_true]
    exact actualOldFullRegularTupleCompleteFiber432 Γ Δ odd p hX hD hMark hVal a I
  · simp [h]

theorem actualOldFullNonlinearRegularCompleteSum432(H:ℕ)(I:Finset ExtLabel):
    (∑a:ActualFullRegularTuple Γ H,actualFullNonlinearRegular Γ odd a I)=
      ∑a:ActualFullRegularTuple Δ H,actualFullNonlinearRegular Δ odd a I:=by
  classical
  let e:=actualOldRegularTupleFiberEquiv432 G0 G1 p hD H
  calc
    _=∑x:(Σa:ActualFullRegularTuple Δ H,∀i:Fin a.1.val,T (a.2 i)),
      actualFullNonlinearRegular Γ odd (actualOldRegularTupleLift432 G0 G1 p hD x.1 x.2) I:=
      Fintype.sum_equiv e _ _ (fun a=>rfl)
    _=_:=by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro a _
      exact (actualOldFullNonlinearRegularTupleFiber432 Γ Δ odd p hX hD hMark hVal a I).symm

end
end Step17Source.Occupied.Marked
