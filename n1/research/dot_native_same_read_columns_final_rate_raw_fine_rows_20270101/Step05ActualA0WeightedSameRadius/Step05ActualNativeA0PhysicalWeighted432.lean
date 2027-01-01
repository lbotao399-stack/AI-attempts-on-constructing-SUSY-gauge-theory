import Step05ActualNativeA0PhysicalRootKernel432
import Step05ActualNativeJointCellShell432
import ActualOrdinaryEllCoverGeomCore432

/-! Exact original physical stationary A0 cover matrix has weighted
pointwise and row/column caps before coarse period. The zero frame
block and all repeated integer cover aliases are literal; same original
centered coefficient and actual endpoint distance. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeInverseShell851
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance a0WeightN:NeZero N.val:=⟨N.ne_zero⟩
local instance a0WeightM:NeZero M.val:=⟨M.ne_zero⟩
local instance a0WeightMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Y" => RawTopOriginalJointTangent432 N M
local notation "Z" => Link M.val×Fin 3

def rawTopNativeCoarseSourceAnchor432(q:Z):NativeSite M.val:=toNativeSite q.1.1

theorem rawTopNativeCoarseSourceShell432(η:ℝ)(hη:0<η)(z:NativeSite M.val):
    ∑q:Z,Real.exp (-η*dist z (rawTopNativeCoarseSourceAnchor432 q))≤12*nativeShellConstant η:=by
  classical
  let f:=fun y:Site M.val=>Real.exp (-η*dist z (toNativeSite y))
  have hCoarse:(∑y:Site M.val,f y)≤nativeShellConstant η:=by
    have he:(∑y:Site M.val,f y)=∑y:NativeSite M.val,Real.exp (-η*dist z y):=
      Fintype.sum_equiv (actualOldNativeSiteEquiv432 M) _ _ (fun _=>rfl)
    rw [he]
    exact actualNativeShellSum (G:=NativeSite M.val) (fun x=>x) (fun _=>(0,0))
      (fun x y h=>congrArg Prod.fst h) z η hη
  have hc {A B C:Type}[Fintype A][Fintype B][Fintype C](g:A→ℝ):
      (∑p:(A×B)×C,g p.1.1)=(Fintype.card B:ℝ)*(Fintype.card C:ℝ)*(∑x:A,g x):=by
    simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    simp_rw [←mul_assoc,←Finset.mul_sum]
  have he:(∑q:Z,f q.1.1)=12*∑x:Site M.val,f x:=by
    have hh:=hc (A:=Site M.val) (B:=Fin 4) (C:=Fin 3) f
    norm_num at hh; exact hh
  change (∑q:Z,f q.1.1)≤_
  rw [he]
  exact mul_le_mul_of_nonneg_left hCoarse (by norm_num)

theorem rawTopNativeA0PhysicalRootPointwise432(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (η B:ℝ)(hη:0<η)(hB:0≤B)
    (hCap:∀r:HistAlias step.L,∀i j:Fin 4,∀z:LiftVector,
      |actualA0LiteralCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step r i j z|≤
        B*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))(p:Y)(q:Z):
    let a:=rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L
    let b:=rawTopNativeCoarseSourceAnchor432 (M:=M)
    let H:=∑'z:LiftVector,Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))
    |rawTopNativeA0PhysicalRootMatrix432 (N:=N) (M:=M) steps step p q|≤
      B*H*Real.exp (-(η/2)*dist (a p) (b q)):=by
  classical
  intro a b H
  have hLeaf(z:LiftVector):|rawTopNativeA0PhysicalRootLeaf432 steps step z p q|≤
      (B*Real.exp (-(η/2)*dist (a p) (b q)))*Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
    cases p with
    | inr y=>simp [rawTopNativeA0PhysicalRootLeaf432];positivity
    | inl t=>
      rcases t with ⟨e,c⟩
      change |if rawTopNativeA0PhysicalEndpoint432 (M:=M) step e.1 z=q.1.1∧c=q.2 then
        actualA0LiteralCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step
          (actualA0OriginalNativeRegisteredResidue432 step e.1) e.2 q.1.2 z else 0|≤_
      split
      · rename_i h
        have hd:dist (a (.inl (e,c))) (b q)≤(actualOrdinaryEllCoverLength432 z:ℝ):=by
          change dist (nativeCenteredParent (m:=M.val) step.L e.1) (toNativeSite q.1.1)≤_
          rw [←h.1]
          exact rawTopNativeA0PhysicalEndpointDistance432 step e.1 z
        refine (hCap _ _ _ _).trans ?_
        have he: -η*(actualOrdinaryEllCoverLength432 z:ℝ)≤
            -(η/2)*dist (a (.inl (e,c))) (b q) + -(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ):=by
          nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hd)]
        rw [mul_assoc,←Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hB
      · simp only [abs_zero]
        positivity
  have hs:Summable (fun z:LiftVector=>Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))):=by
    have h:=actualOrdinaryEllCoverGeomSummable432 (Real.exp (-(η/2)))
      (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    convert h using 1
    funext z
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  have hsW:Summable (fun z:LiftVector=>(B*Real.exp (-(η/2)*dist (a p) (b q)))*Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))):=hs.mul_left _
  have hAbs:Summable (fun z=>|rawTopNativeA0PhysicalRootLeaf432 steps step z p q|):=
    Summable.of_nonneg_of_le (fun _=>abs_nonneg _) hLeaf hsW
  unfold rawTopNativeA0PhysicalRootMatrix432
  have hN:Summable (fun z=>‖rawTopNativeA0PhysicalRootLeaf432 steps step z p q‖):=by simpa only [Real.norm_eq_abs] using hAbs
  have hT:|∑'z,rawTopNativeA0PhysicalRootLeaf432 steps step z p q|≤∑'z,|rawTopNativeA0PhysicalRootLeaf432 steps step z p q|:=by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hN
  refine hT.trans ?_
  have hh:=hAbs.tsum_le_tsum hLeaf hsW
  rw [tsum_mul_left] at hh
  exact hh.trans_eq (by unfold H;ring)

theorem rawTopNativeA0PhysicalWeighted432(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(η B:ℝ)(hη:0<η)(hB:0≤B)
    (hCap:∀r:HistAlias step.L,∀i j:Fin 4,∀z:LiftVector,
      |actualA0LiteralCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step r i j z|≤
        B*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))):
    let a:=rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L
    let b:=rawTopNativeCoarseSourceAnchor432 (M:=M)
    let H:=∑'z:LiftVector,Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))
    let A0:=rawTopNativeA0PhysicalRootMatrix432 (N:=N) (M:=M) steps step
    (∀p:Y,∑q:Z,rawTopNativeRectWeight432 a b (η/4) A0 p q≤
      B*H*(12*nativeShellConstant (η/4)))∧
    (∀q:Z,∑p:Y,rawTopNativeRectWeight432 a b (η/4) A0 p q≤
      B*H*(3*(4*(step.L:ℝ)^4+1)*nativeShellConstant (η/4))) :=by
  intro a b H A0
  have hBH:0≤B*H:=mul_nonneg hB (tsum_nonneg (fun _=>by positivity))
  have hPt(p:Y)(q:Z):rawTopNativeRectWeight432 a b (η/4) A0 p q≤
      B*H*Real.exp (-(η/4)*dist (a p) (b q)):=by
    unfold rawTopNativeRectWeight432
    refine (mul_le_mul_of_nonneg_left (rawTopNativeA0PhysicalRootPointwise432 steps step η B hη hB hCap p q) (Real.exp_nonneg _)).trans_eq ?_
    rw [show Real.exp (η/4*dist (a p) (b q))*(B*H*Real.exp (-(η/2)*dist (a p) (b q)))=
        B*H*(Real.exp (η/4*dist (a p) (b q))*Real.exp (-(η/2)*dist (a p) (b q))) by ring,←Real.exp_add]
    congr 1
    ring
  constructor
  · intro p
    refine (Finset.sum_le_sum (fun q _=>hPt p q)).trans ?_
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (rawTopNativeCoarseSourceShell432 (η/4) (by linarith) (a p)) hBH
  · intro q
    refine (Finset.sum_le_sum (fun p _=>hPt p q)).trans ?_
    rw [←Finset.mul_sum]
    simp_rw [dist_comm _ (b q)]
    exact mul_le_mul_of_nonneg_left (rawTopNativeJointCellShell432 (hNM:=hNM) (η/4) (by linarith) (b q)) hBH

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCoarseSourceShell432
#print axioms Step17Source.Occupied.Marked.rawTopNativeA0PhysicalRootPointwise432
#print axioms Step17Source.Occupied.Marked.rawTopNativeA0PhysicalWeighted432
