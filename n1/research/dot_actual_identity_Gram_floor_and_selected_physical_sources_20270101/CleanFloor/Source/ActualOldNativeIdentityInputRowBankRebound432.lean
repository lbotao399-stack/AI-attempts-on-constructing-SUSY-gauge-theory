import ActualOldNativeRegisteredFlatPatchSquareRebound432
import ActualOldNativeSelectedStructuralRowZeroRebound432
import OriginalActualSixPhysicalRows851

/-! Exact old actual identity-channel typed input row bank, same
InputRow FC⊕BC from original evaluator. No disjoint probability
law or independent selected row counts. The chosen h0 is the true
identity channel in the final physical source; algebra retains its
literal index. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {H:Type}[DecidableEq H]
abbrev ActualOldIdentityInputRow432(N M:ℕ+)(H:Type):=
  H×InputRow (RegisteredFace N.val) (Link M.val)
local instance : DecidableEq (ActualOldIdentityInputRow432 N M H):=Classical.decEq _

def actualOldIdentityFineRowEmbed432(h0:H)(c:Fin 3):
    RegisteredFace N.val↪ActualOldIdentityInputRow432 N M H where
  toFun f:=(h0,.inl (f,0,c))
  inj' f g h:=by simpa using h

def actualOldIdentityFinePatchRows432(h0:H)(c:Fin 3)(P:Finset (RegisteredFace N.val)):
    Finset (ActualOldIdentityInputRow432 N M H):=
  P.map (actualOldIdentityFineRowEmbed432 (M:=M) h0 c)

def actualOldIdentityCrossingPatchRows432(h0:H)(c:Fin 3)(P:Finset (RegisteredFace N.val))(b:Link M.val):
    Finset (ActualOldIdentityInputRow432 N M H):=
  insert (h0,.inr (b,c)) (actualOldIdentityFinePatchRows432 h0 c P)

theorem actualOldIdentityNoiseNotFinePatch432(h0:H)(c:Fin 3)(P:Finset (RegisteredFace N.val))(b:Link M.val):
    (h0,.inr (b,c))∉actualOldIdentityFinePatchRows432 h0 c P:=by
  intro h
  obtain ⟨f,hf,he⟩:=Finset.mem_map.mp h
  have hh:=congrArg (fun a:ActualOldIdentityInputRow432 N M H=>a.2) he
  change (Sum.inl (f,0,c):InputRow (RegisteredFace N.val) (Link M.val))=Sum.inr (b,c) at hh
  cases hh

theorem actualOldIdentityFinePatchSum432(h0:H)(c:Fin 3)(P:Finset (RegisteredFace N.val))
    (v:ActualOldIdentityInputRow432 N M H→ℝ):
    ∑j∈actualOldIdentityFinePatchRows432 h0 c P,(v j)^2=
      ∑f∈P,(v (h0,.inl (f,0,c)))^2:=by
  unfold actualOldIdentityFinePatchRows432
  rw [Finset.sum_map]
  rfl

theorem actualOldIdentityCrossingPatchSum432(h0:H)(c:Fin 3)(P:Finset (RegisteredFace N.val))
    (b:Link M.val)(v:ActualOldIdentityInputRow432 N M H→ℝ):
    ∑j∈actualOldIdentityCrossingPatchRows432 h0 c P b,(v j)^2=
      (∑f∈P,(v (h0,.inl (f,0,c)))^2)+(v (h0,.inr (b,c)))^2:=by
  unfold actualOldIdentityCrossingPatchRows432
  rw [Finset.sum_insert (actualOldIdentityNoiseNotFinePatch432 h0 c P b),
    actualOldIdentityFinePatchSum432]
  ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldIdentityCrossingPatchSum432
