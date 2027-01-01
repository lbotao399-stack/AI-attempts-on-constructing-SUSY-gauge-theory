import ActualOldNativeAllChannelCopiedAffineRows432
/-! True old actual all-channel row index reorganized as its exact
colorless physical channel/face/slot or bond labels times Fin 3. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
open XuGap.ActualSixPhysicalRows851
noncomputable section
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
abbrev ActualOldNativeAllChannelColorlessRow432:=ActualOldNativeAffineChannel432×((RegisteredFace N.val×Fin 2)⊕Link M.val)
def actualOldNativeAllChannelColorRowEquiv432:ActualOldNativeAllChannelInputRow432 N M≃(ActualOldNativeAllChannelColorlessRow432 N M×Fin 3) where
  toFun r:=match r.2 with
    | .inl (f,i,c)=>((r.1,.inl (f,i)),c)
    | .inr (e,c)=>((r.1,.inr e),c)
  invFun r:=match r.1.2 with
    | .inl (f,i)=>(r.1.1,.inl (f,i,r.2))
    | .inr e=>(r.1.1,.inr (e,r.2))
  left_inv:=by rintro ⟨h,r⟩;rcases r with ⟨f,i,c⟩|⟨e,c⟩ <;> rfl
  right_inv:=by rintro ⟨⟨h,r⟩,c⟩;rcases r with ⟨f,i⟩|e <;> rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelColorRowEquiv432
