import ActualOldFullOmittedRegularProjection432

/-! Exact original finite omitted regular correction sum after
local completed label fiber compression. Same genuine selected
flagged image, true union-hit, same tuple supports/Ursell/marked
occurrence roster and full completed value sums. No per-flag-hit
duplication. Correction copies and their separate factorial
still require total-even homogeneous multinomial. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFlaggedCorrectionOwner851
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
variable (F:Finset Label)(F':Finset Label')(hF:F.image p=F')

theorem actualOldFullOmittedRegularCompleteSum432(H:ℕ)(I:Finset ExtLabel):
    (∑a∈actualFullOmittedRegular Γ F (H:=H),-(actualFullRegularTupleBank Γ odd a I))=
      ∑a∈actualFullOmittedRegular Δ F' (H:=H),-(actualFullRegularTupleBank Δ odd a I):=by
  classical
  let e:=actualOldRegularTupleFiberEquiv432 G0 G1 p hD H
  have h0:(Finset.univ.filter fun a:ActualFullRegularTuple Γ H=>a∈actualFullOmittedRegular Γ F)=
      actualFullOmittedRegular Γ F:=by ext a;simp
  have h1:(Finset.univ.filter fun a:ActualFullRegularTuple Δ H=>a∈actualFullOmittedRegular Δ F')=
      actualFullOmittedRegular Δ F':=by ext a;simp
  rw [←h0,←h1,Finset.sum_filter,Finset.sum_filter]
  calc
    _=∑x:(Σa:ActualFullRegularTuple Δ H,∀i:Fin a.1.val,T(a.2 i)),
      if x.1∈actualFullOmittedRegular Δ F' then
        -(actualFullRegularTupleBank Γ odd (actualOldRegularTupleLift432 G0 G1 p hD x.1 x.2) I)
      else 0:=by
        apply Fintype.sum_equiv e
        intro a
        rw [actualOldFullOmittedRegularProjection432 Γ Δ p hX hD F F' hF]
        rfl
    _=_:=by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h:a∈actualFullOmittedRegular Δ F'
      · simp only [h,if_true,Finset.sum_neg_distrib]
        rw [actualOldFullRegularTupleCompleteFiber432 Γ Δ odd p hX hD hMark hVal]
      · simp [h]

end
end Step17Source.Occupied.Marked
