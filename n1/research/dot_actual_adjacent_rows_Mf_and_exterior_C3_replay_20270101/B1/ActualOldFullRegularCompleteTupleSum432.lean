import ActualOldRegularTupleFiberEquiv432
import ActualOldFullRegularActualTupleFiniteFiber432

/-! Exact original whole regular connected bank summed over
the actual finite ordered tuple type, compressed at completed
activity labels with genuine common physical X/D and full
ordered markedInput. No arbitrary Ursell hypothesis: original
edge set is literally preserved by the actual tuple lift.
All original actual local fiber values already outer-completed.
Source only. -/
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

theorem actualOldFullRegularTupleCompleteFiber432 {H:ℕ}(a:ActualFullRegularTuple Δ H)
    (I:Finset ExtLabel):
    actualFullRegularTupleBank Δ odd a I=
      ∑f:∀i:Fin a.1.val,T (a.2 i),actualFullRegularTupleBank Γ odd
        (actualOldRegularTupleLift432 G0 G1 p hD a f) I:=by
  classical
  let G:=fun (i:Fin a.1.val)(t:T(a.2 i))=>Γ t.val.val
  apply actualOldFullRegularActualTupleFiniteFiber432 Γ Δ odd a
    (fun i=>T(a.2 i)) G (fun f=>actualOldRegularTupleLift432 G0 G1 p hD a f)
  · intro f; rfl
  · intro f i; rfl
  · intro i t
    have he:p t.val.val=(a.2 i).val:=congrArg Subtype.val t.property
    exact (hMark t.val.val).trans (by rw [he])
  · exact fun i=>hVal (a.2 i)
  · intro f
    exact actualOldRegularTupleLiftUrsell432 G0 G1 p hX hD a f

theorem actualOldFullRegularCompleteTupleSum432 (H:ℕ)(I:Finset ExtLabel):
    (∑a:ActualFullRegularTuple Γ H,actualFullRegularTupleBank Γ odd a I)=
      ∑a:ActualFullRegularTuple Δ H,actualFullRegularTupleBank Δ odd a I:=by
  classical
  let e:=actualOldRegularTupleFiberEquiv432 G0 G1 p hD H
  calc
    _=∑x:(Σa:ActualFullRegularTuple Δ H,∀i:Fin a.1.val,T (a.2 i)),
      actualFullRegularTupleBank Γ odd (actualOldRegularTupleLift432 G0 G1 p hD x.1 x.2) I:=
      Fintype.sum_equiv e _ _ (fun a=>rfl)
    _=_:=by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro a _
      exact (actualOldFullRegularTupleCompleteFiber432 Γ Δ odd p hX hD hMark hVal a I).symm

end
end Step17Source.Occupied.Marked
