import XuGap.ActualCommonRNScalarIsometry
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))

include P hDense hGround hTrans in
theorem actualRNGroundEval_fixed (a:{A:Set Λ // MeasurableSet A}→₀ℂ):
    S.cut 0 (actualRNGroundEval (F:=F) p a)=actualRNGroundEval (F:=F) p a:=by
  simp only [actualRNGroundEval,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro A _
  rw [actualCommonGraph_groundImage hDense hGround hTrans (p A) (P.graph A A.property)]

include hDense hGround hTrans in
theorem actualRNScalarGroundMap_fixed (c:Lp ℂ 2 (actualCommonCenterMeasure p P)):
    S.cut 0 (actualRNScalarGroundMap p P c)=actualRNScalarGroundMap p P c:=by
  have hd:DenseRange (actualRNScalarEval p P):=actualRNScalarEval_dense p P
  refine hd.induction_on c ?_ ?_
  · exact isClosed_eq ((S.cut 0).continuous.comp (actualRNScalarGroundMap p P).continuous)
       (actualRNScalarGroundMap p P).continuous
  · intro a
    rw [actualRNScalarGroundMap_read,actualRNGroundEval_fixed p P hDense hGround hTrans]

/-- This is precisely the scalar spectral theorem source of the actual
central PVM: bounded simple multipliers on Ω approximate every actual ZΩ
vector. It refers to the literal GraphComm and does not assume G rank one
or a separately chosen diagonal representation. -/
def ActualCentralPVMCyclicSimple : Prop :=
  ∀ X:H→L[ℂ]H,GraphComm S.resolution.dense (F.fields univ) X→
    X F.vacuum∈closure (range (actualRNGroundEval (F:=F) p))

include hDense hGround hTrans in
theorem actualRNScalarGround_range
    (hP:ActualCentralPVMCyclicSimple (F:=F) p):
    range (actualRNScalarGroundMap p P)=
      (↑(LinearMap.range (S.cut 0).toLinearMap):Set H):=by
  apply subset_antisymm
  · rintro _ ⟨c,rfl⟩
    exact ⟨actualRNScalarGroundMap p P c,actualRNScalarGroundMap_fixed p P hDense hGround hTrans c⟩
  · intro v hv
    have hC:IsClosed (range (actualRNScalarGroundMap p P)) :=
      (actualRNScalarGroundIso p P).isometry.isClosedEmbedding.isClosed_range
    have hsub:range (actualRNGroundEval (F:=F) p)⊆range (actualRNScalarGroundMap p P):=by
      rintro _ ⟨a,rfl⟩
      exact ⟨actualRNScalarEval p P a,actualRNScalarGroundMap_read p P a⟩
    have he:=actualCommonGraphVacuum_cyclic hDense hGround hTrans
    rw [←he] at hv
    apply closure_minimal _ hC hv
    rintro _ ⟨X,hX,rfl⟩
    exact closure_minimal hsub hC (hP X hX)

include hDense hGround hTrans in
/-- Every actual projected word has a scalar L² preimage on the very
same central probability space, from the literal common cyclic G. -/
theorem actualRNScalarGround_projectedWord
    (hP:ActualCentralPVMCyclicSimple (F:=F) p) (v:H):
    ∃ c:Lp ℂ 2 (actualCommonCenterMeasure p P),
      actualRNScalarGroundMap p P c=S.cut 0 v:=by
  rw [←Set.mem_range,actualRNScalarGround_range p P hDense hGround hTrans hP]
  exact ⟨v,rfl⟩

#print axioms XuGap.actualRNGroundEval_fixed
#print axioms XuGap.actualRNScalarGroundMap_fixed
#print axioms XuGap.actualRNScalarGround_range
#print axioms XuGap.actualRNScalarGround_projectedWord
end XuGap
