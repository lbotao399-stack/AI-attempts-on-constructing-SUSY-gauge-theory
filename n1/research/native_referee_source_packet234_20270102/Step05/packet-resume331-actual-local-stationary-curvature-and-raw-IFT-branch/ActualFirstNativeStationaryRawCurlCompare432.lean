import ActualFirstNativeGeneratedAffineCompare432

/-! Actual physical raw curvature of the finite stationary active
solution compared with its genuine local affine gauge source.
The four literal stored reads at the physical positive face are paid
separately; non-active tree slots are exactly zero on both fields.
No independent curl fit or global periodic affine potential. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFirstNativeGeneratedActiveCurlPrice432(F:ActualAuxiliaryForestPaths (N*2).val)
    (x y:↥(actualFirstNativeTreeActive432 N F)→ℝ)(p:Site (N*2).val)(i j:Fin 4)(c:Fin 3)
    (E:ℝ)(hE:0≤E)
    (hRead:∀q:Link (N*2).val×Fin 3,q=((p,i),c)∨q=((advance p i,j),c)∨q=((advance p j,i),c)∨q=((p,j),c)→
      ∀h:q∈actualFirstNativeTreeActive432 N F,|x ⟨q,h⟩-y ⟨q,h⟩|≤E):
    |curl (fun e=>actualFirstNativeTreeExtend432 N F x (e,c)) p i j-
      curl (fun e=>actualFirstNativeTreeExtend432 N F y (e,c)) p i j|≤4*E:=by
  classical
  let A:=actualFirstNativeTreeExtend432 N F x
  let B:=actualFirstNativeTreeExtend432 N F y
  have h(q:Link (N*2).val×Fin 3)(hq:q=((p,i),c)∨q=((advance p i,j),c)∨q=((advance p j,i),c)∨q=((p,j),c)):
      |A q-B q|≤E:=by
    by_cases hm:q∈actualFirstNativeTreeActive432 N F
    · change |actualFirstNativeTreeExtend432 N F x q-actualFirstNativeTreeExtend432 N F y q|≤E
      unfold actualFirstNativeTreeExtend432
      rw [dif_pos hm,dif_pos hm]
      exact hRead q hq hm
    · change |actualFirstNativeTreeExtend432 N F x q-actualFirstNativeTreeExtend432 N F y q|≤E
      unfold actualFirstNativeTreeExtend432
      rw [dif_neg hm,dif_neg hm,sub_self,abs_zero]
      exact hE
  let u:=A ((p,i),c)-B ((p,i),c)
  let v:=A ((advance p i,j),c)-B ((advance p i,j),c)
  let w:=A ((advance p j,i),c)-B ((advance p j,i),c)
  let z:=A ((p,j),c)-B ((p,j),c)
  have hu:|u|≤E:=h _ (Or.inl rfl)
  have hv:|v|≤E:=h _ (Or.inr (Or.inl rfl))
  have hw:|w|≤E:=h _ (Or.inr (Or.inr (Or.inl rfl)))
  have hz:|z|≤E:=h _ (Or.inr (Or.inr (Or.inr rfl)))
  change |A ((p,i),c)+A ((advance p i,j),c)-A ((advance p j,i),c)-A ((p,j),c)-
    (B ((p,i),c)+B ((advance p i,j),c)-B ((advance p j,i),c)-B ((p,j),c))|≤_
  rw [show A ((p,i),c)+A ((advance p i,j),c)-A ((advance p j,i),c)-A ((p,j),c)-
    (B ((p,i),c)+B ((advance p i,j),c)-B ((advance p j,i),c)-B ((p,j),c))=u+v-w-z by dsimp [u,v,w,z];ring]
  linarith [abs_sub (u+v-w) z,abs_sub (u+v) w,abs_add_le u v]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeGeneratedActiveCurlPrice432
