import YM.CF.Dial.Shawl
import YM.CF.Index.Split

/-! The actual upper reference projection tickA has rank exactly one
half of the literal target finite spin-color-site dimension. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Dial YM.CF.SU YM.CF.Fock YM.CF.Index.Section Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
noncomputable section
set_option maxHeartbeats 700000

def actualPortUpperEquiv432 (N:Side):{x:Model N // x∈upperP N}≃Site N×Fin 2×YM.CF.SU.Slot where
  toFun x:=(x.val.1,⟨x.val.2.1.val,by simpa [upperP,plusHalf] using x.property⟩,x.val.2.2)
  invFun x:=⟨(x.1,⟨x.2.1.val,by have h:=x.2.1.isLt;omega⟩,x.2.2),by simp [upperP,plusHalf]; have h:=x.2.1.isLt; omega⟩
  left_inv x:=by apply Subtype.ext;rcases x.val with ⟨a,b,c⟩;rfl
  right_inv x:=by rcases x with ⟨a,b,c⟩;rfl

theorem actualPortTickRankTargetLight432 (N:Side):
    ((tickA N).rank:ℂ)=(1/2:ℂ)*(Fintype.card (Site N×Fin 4×Fin 3):ℂ):=by
  have ht:=trace_rank (cutM_idp (upperP N)).isIdempotentElem
  rw [trace_cut] at ht
  unfold tickA portW
  rw [Matrix.rank_submatrix,←ht]
  have hc:=Fintype.card_congr (actualPortUpperEquiv432 N)
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at hc
  rw [hc]
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,YM.CF.SU.slots]
  ring
end
end Paper
#print axioms Paper.actualPortTickRankTargetLight432
