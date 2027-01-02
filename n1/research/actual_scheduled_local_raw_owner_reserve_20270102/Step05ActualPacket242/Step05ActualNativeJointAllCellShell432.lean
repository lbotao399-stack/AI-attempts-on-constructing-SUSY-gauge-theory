import Step05ActualNativeJointAllBasis432
import Step05ActualNativeJointCellShell432

/-! Exact physical all-input shell consists of the actual joint tangent
cell plus the original twelve coarse-strike slots per coarse site.
No lattice-period cardinal appears in the true weighted shell. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeInverseShell851
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance :NeZero N.val:=⟨N.ne_zero⟩
local instance :NeZero M.val:=⟨M.ne_zero⟩
local instance :PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "S"=>RawTopNativeJointAllSlot432 N M
local notation "Y"=>RawTopOriginalJointTangent432 N M
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}

def rawTopNativeJointAllAnchor432(L:ℕ):S→NativeSite M.val
  | .inl u=>nativeCenteredParent (m:=M.val) L u.1.1
  | .inr (.inl u)=>toNativeSite u.1
  | .inr (.inr u)=>toNativeSite u.1.1

theorem rawTopNativeActualCoarseStrikeShell432(η:ℝ)(hη:0<η)(z:NativeSite M.val):
    ∑q:Link M.val×Fin 3,Real.exp (-η*dist z (toNativeSite q.1.1))≤12*nativeShellConstant η:=by
  classical
  have h:∑q:Link M.val×Fin 3,Real.exp (-η*dist z (toNativeSite q.1.1))=
      ∑q:Site M.val,∑i:Fin 4,∑c:Fin 3,Real.exp (-η*dist z (toNativeSite q)):=by
    calc
      _=∑q:Link M.val,∑c:Fin 3,Real.exp (-η*dist z (toNativeSite q.1)):=Fintype.sum_prod_type _
      _=∑q:Site M.val,∑i:Fin 4,∑c:Fin 3,Real.exp (-η*dist z (toNativeSite q)):=Fintype.sum_prod_type _
  rw [h]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hS:(∑q:Site M.val,Real.exp (-η*dist z (toNativeSite q)))≤nativeShellConstant η:=by
    have he:=Fintype.sum_equiv (actualOldNativeSiteEquiv432 M) (fun q:Site M.val=>Real.exp (-η*dist z (toNativeSite q)))
      (fun q:NativeSite M.val=>Real.exp (-η*dist z q)) (fun _=>rfl)
    rw [he]
    exact actualNativeShellSum (G:=NativeSite M.val) (fun x=>x) (fun _=>(0,0))
      (fun x y h=>congrArg Prod.fst h) z η hη
  calc
    _=12*(∑q:Site M.val,Real.exp (-η*dist z (toNativeSite q))):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _≤_:=mul_le_mul_of_nonneg_left hS (by norm_num)

include hNM in
theorem rawTopNativeActualJointAllShell432(η:ℝ)(hη:0<η)(z:NativeSite M.val):
    ∑q:S,Real.exp (-η*dist z (rawTopNativeJointAllAnchor432 (N:=N) (M:=M) step.L q))≤
      3*(4*(step.L:ℝ)^4+5)*nativeShellConstant η:=by
  classical
  let E:(Y⊕(Link M.val×Fin 3))≃S:=Equiv.sumAssoc (Link N.val×Fin 3) (Site M.val×Fin 3) (Link M.val×Fin 3)
  have he:∑q:Y⊕(Link M.val×Fin 3),(match q with
      | .inl u=>Real.exp (-η*dist z (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L u))
      | .inr u=>Real.exp (-η*dist z (toNativeSite u.1.1)))=
      ∑q:S,Real.exp (-η*dist z (rawTopNativeJointAllAnchor432 (N:=N) (M:=M) step.L q)):=by
    apply Fintype.sum_equiv E
    intro q
    rcases q with q|q
    · cases q <;>rfl
    · rfl
  rw [←he,Fintype.sum_sum_type]
  refine (add_le_add (rawTopNativeJointCellShell432 (hNM:=hNM) η hη z)
    (rawTopNativeActualCoarseStrikeShell432 (M:=M) η hη z)).trans_eq ?_
  ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualCoarseStrikeShell432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualJointAllShell432
