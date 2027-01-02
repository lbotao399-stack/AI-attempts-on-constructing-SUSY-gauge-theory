import ActualFirstNativeThreeGridTokenCore432
import ActualFirstNativeXiLiteralW1BankRead432
/-! Exact original three-grid token evaluation, distinguishing raw2N
from actual MID and all four repaired/compatible bank fields. The
literal seven numerical W1 tokens inject without changing their values. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
set_option quotPrecheck false
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
def actualFirstNativeThreeGridTokenValue432(U:Config (N*2).val)(Vr:Config N.val)(p:ActualOldNativeHeldPair432 N.val M.val):
    ActualFirstPhysicalRead432 N M→SU2
  | .raw e=>U e
  | .midRaw e=>Vr e
  | .column e=>p.Vcolumn e
  | .incoming e=>p.Vstar e
  | .compatible e=>p.Vf e
  | .coarse e=>p.Ustar e
  | _=>1
theorem actualFirstNativeW1OriginalTokenValueEq432(U:Config (N*2).val)(Vr:Config N.val)
    (p:ActualOldNativeHeldPair432 N.val M.val)(t:ActualOldCorrectedPhysicalRead432 N.val M.val):
    actualFirstNativeThreeGridTokenValue432 N M U Vr p (actualFirstNativeW1OriginalToken432 N M t)=
      actualFirstNativeCorrectedTokenValue432 Vr p t:=by
  rcases t with t|t
  · cases t <;> rfl
  · rfl
theorem actualFirstNativeW1OriginalTokenReadListEq432(U U':Config (N*2).val)(Vr Vr':Config N.val)
    (p p':ActualOldNativeHeldPair432 N.val M.val)(r:List (ActualOldCorrectedPhysicalRead432 N.val M.val))
    (h:∀t∈r.map (actualFirstNativeW1OriginalToken432 N M),
      actualFirstNativeThreeGridTokenValue432 N M U Vr p t=actualFirstNativeThreeGridTokenValue432 N M U' Vr' p' t):
    ∀t∈r,actualFirstNativeCorrectedTokenValue432 Vr p t=actualFirstNativeCorrectedTokenValue432 Vr' p' t:=by
  intro t ht
  rw [←actualFirstNativeW1OriginalTokenValueEq432 N M U,←actualFirstNativeW1OriginalTokenValueEq432 N M U']
  exact h _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeW1OriginalTokenValueEq432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeW1OriginalTokenReadListEq432
