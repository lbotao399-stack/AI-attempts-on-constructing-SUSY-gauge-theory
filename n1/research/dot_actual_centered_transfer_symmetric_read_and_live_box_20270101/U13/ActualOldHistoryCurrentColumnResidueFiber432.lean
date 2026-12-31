import ActualFirstVariableSameXBank432

/-! Actual variable current smooth column centered-box residue
law: first genuine box digits are determined uniquely by the
required mod-L offset and remaining ordered J−1 boxes. This
does not deduplicate equal lifted offsets. Source-only. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable (L k:ℕ)(hL:0<L)
local instance : NeZero L:=⟨by omega⟩

def actualOldColumnOffsetResidue432(m:ℕ)(d:ActualFirstVariableOffsetChoice L m):Fin 4→ZMod L:=
  fun i=>(actualFirstVariableOffset L m d i:ZMod L)

def actualOldColumnResidueFirstBox432(z:Fin 4→ZMod L)(d:ActualFirstVariableOffsetChoice L k):Fin 4→Fin L:=
  fun i=>⟨(z i-(actualFirstVariableOffset L k d i:ZMod L)+(((L-1)/2:ℕ):ZMod L)).val,
    ZMod.val_lt _⟩

def actualOldColumnResidueComplete432(z:Fin 4→ZMod L)(d:ActualFirstVariableOffsetChoice L k):
    ActualFirstVariableOffsetChoice L (k+1):=
  Fin.cons (actualOldColumnResidueFirstBox432 L k hL z d) d

theorem actualOldColumnOffsetCons432(d0:Fin 4→Fin L)(d:ActualFirstVariableOffsetChoice L k)(i:Fin 4):
    actualFirstVariableOffset L (k+1) (Fin.cons d0 d) i=
      (d0 i).val-(((L-1)/2:ℕ):ℤ)+actualFirstVariableOffset L k d i:=by
  unfold actualFirstVariableOffset
  rw [Fin.sum_univ_succ]
  rfl

theorem actualOldColumnCompleteResidue432(z:Fin 4→ZMod L)(d:ActualFirstVariableOffsetChoice L k):
    actualOldColumnOffsetResidue432 L (k+1) (actualOldColumnResidueComplete432 L k hL z d)=z:=by
  funext i
  unfold actualOldColumnOffsetResidue432 actualOldColumnResidueComplete432
  rw [actualOldColumnOffsetCons432]
  simp only [Int.cast_add,Int.cast_sub,Int.cast_natCast]
  unfold actualOldColumnResidueFirstBox432
  rw [ZMod.natCast_zmod_val]
  abel

/-- Exact fiber bijection: one original first box per tail.
All actual numbered tail choices, even equal physical offsets,
remain distinct. -/
def actualOldColumnResidueFiberEquiv432(z:Fin 4→ZMod L):
    ActualFirstVariableOffsetChoice L k≃
      {d:ActualFirstVariableOffsetChoice L (k+1)//actualOldColumnOffsetResidue432 L (k+1) d=z} where
  toFun d:=⟨actualOldColumnResidueComplete432 L k hL z d,actualOldColumnCompleteResidue432 L k hL z d⟩
  invFun d:=Fin.tail d.val
  left_inv d:=by simp [actualOldColumnResidueComplete432]
  right_inv d:=by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun i=>by simp [actualOldColumnResidueComplete432]) j
    funext i
    apply Fin.ext
    have he:=congrFun d.property i
    have hd:d.val=Fin.cons (d.val 0) (Fin.tail d.val):=by simp
    rw [hd] at he
    unfold actualOldColumnOffsetResidue432 at he
    rw [actualOldColumnOffsetCons432] at he
    push_cast at he
    have he':((d.val 0 i).val:ZMod L)=z i-
        (actualFirstVariableOffset L k (Fin.tail d.val) i:ZMod L)+(((L-1)/2:ℕ):ZMod L):=by
      abel_nf at he ⊢
      exact he
    change (z i-(actualFirstVariableOffset L k (Fin.tail d.val) i:ZMod L)+
      (((L-1)/2:ℕ):ZMod L)).val=(d.val 0 i).val
    rw [←he',ZMod.val_natCast_of_lt (d.val 0 i).isLt]

theorem actualOldColumnResidueFiberCard432(z:Fin 4→ZMod L):
    Fintype.card {d:ActualFirstVariableOffsetChoice L (k+1)//
      actualOldColumnOffsetResidue432 L (k+1) d=z}=L^(4*k):=by
  classical
  rw [←Fintype.card_congr (actualOldColumnResidueFiberEquiv432 L k hL z)]
  simp [ActualFirstVariableOffsetChoice,Fintype.card_fun,←pow_mul]

end
end Step17Source.Occupied.Marked
