import Step05ActualNativeGaugeCellShell432
import Step05ActualNativeJointAnchor432

/-! Exact native joint tangent shell: every coarse cell has
3(4L^4+1) slots, retaining the original fine-link and coarse-frame
labels separately. Uses the physical cell equivalence, not a
bound proportional to the number of coarse cells. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeInverseShell851
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance jShellConsumerN:NeZero N.val:=⟨N.ne_zero⟩
local instance jShellConsumerM:NeZero M.val:=⟨M.ne_zero⟩
local instance jShellConsumerMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "Y" => RawTopOriginalJointTangent432 N M

private theorem rawTopNativeTripleFiberSum432 {A B C:Type}[Fintype A][Fintype B][Fintype C](f:A→ℝ):
    (∑x:A×B×C,f x.1)=(Fintype.card B:ℝ)*(Fintype.card C:ℝ)*(∑x:A,f x):=by
  classical
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp_rw [←mul_assoc,←Finset.mul_sum]
include hNM in
theorem rawTopNativeJointCellShell432(η:ℝ)(hη:0<η)(z:NativeSite M.val):
    ∑q:Y,Real.exp (-η*dist z (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L q))≤
      3*(4*(step.L:ℝ)^4+1)*nativeShellConstant η:=by
  classical
  let a:=rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L
  let E:=rawTopNativeJointCellEquiv432 (hNM:=hNM)
  have hsum:(∑q:Y,Real.exp (-η*dist z (a q)))=
      ∑x:RawTopCoarseFourierSite432 M.val×RawTopBlochSlot432 step.L×Fin 3,Real.exp (-η*dist z x.1):=
    Fintype.sum_equiv E _ _ (fun q=>congrArg (fun y:NativeSite M.val=>Real.exp (-η*dist z y)) (rawTopNativeJointCellAnchor432 (hNM:=hNM) q))
  have hCoarse:(∑y:NativeSite M.val,Real.exp (-η*dist z y))≤nativeShellConstant η:=
    actualNativeShellSum (G:=NativeSite M.val) (fun x=>x) (fun _=>(0,0))
      (fun x y h=>congrArg Prod.fst h) z η hη
  rw [hsum]
  have he:=rawTopNativeTripleFiberSum432 (A:=RawTopCoarseFourierSite432 M.val) (B:=RawTopBlochSlot432 step.L) (C:=Fin 3)
    (fun y=>Real.exp (-η*dist z y))
  rw [he]
  have hc:(Fintype.card (RawTopBlochSlot432 step.L):ℝ)=4*(step.L:ℝ)^4+1:=by
    unfold RawTopBlochSlot432
    simp [Fintype.card_sum,Fintype.card_prod,Fintype.card_pi]
    ring
  rw [hc,Fintype.card_fin]
  push_cast
  rw [mul_comm (4*(step.L:ℝ)^4+1) (3:ℝ)]

  exact mul_le_mul_of_nonneg_left hCoarse (by positivity)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointCellAnchor432
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointCellShell432
