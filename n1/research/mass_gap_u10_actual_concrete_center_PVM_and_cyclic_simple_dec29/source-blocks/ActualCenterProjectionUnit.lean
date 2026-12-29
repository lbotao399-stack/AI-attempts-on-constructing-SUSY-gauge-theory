import XuGap.ActualCenterProjectionLimit
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported ENNReal
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖)
 (w:ℕ→H) (hw:DenseRange w)
include hw in
theorem actualCenterDenseOp_eq (U V:H→L[ℂ]H) (h:∀ i,U (w i)=V (w i)):U=V:=by
  ext v
  exact hw.induction_on v (isClosed_eq U.continuous V.continuous) h
theorem actualCenterProjection_unitConst (A:Set X) (hA:MeasurableSet A)
    (g:C_c(X,ℝ)) (hg:∀ x,g x=actualCenterIndicator A x):
    actualCenterProjection T hT w hw A=T (actualCenterRealContinuous g):=by
  rw [actualCenterProjection_read T hT w hw A hA]
  let P:=actualCenterProjectionData T hT w hw A hA
  apply actualCenterDenseOp_eq w hw
  intro i
  have hh:Tendsto (fun n=>dist (T (actualCenterRealContinuous (P.approx n)) (w i))
      (T (actualCenterRealContinuous g) (w i))) atTop (𝓝 0):=by
    simp_rw [actualCenterRealReadDist T (w i),hg]
    exact (ENNReal.tendsto_toReal (a:=0) (by simp)).comp (P.L2read i)
  exact tendsto_nhds_unique (P.strong (w i)) (tendsto_iff_dist_tendsto_zero.2 hh)
theorem actualCenterProjection_zero:
    actualCenterProjection T hT w hw ∅=0:=by
  rw [actualCenterProjection_unitConst T hT w hw ∅ MeasurableSet.empty 0 (fun x=>by simp [actualCenterIndicator])]
  have he:actualCenterRealContinuous (0:C_c(X,ℝ))=0:=by ext x;simp [actualCenterRealContinuous]
  rw [he,map_zero]
theorem actualCenterProjection_one:
    actualCenterProjection T hT w hw univ=1:=by
  let g:C_c(X,ℝ):=⟨1,HasCompactSupport.of_compactSpace _⟩
  have hg:∀ x,g x=actualCenterIndicator univ x:=by intro x;simp [g,actualCenterIndicator]
  rw [actualCenterProjection_unitConst T hT w hw univ MeasurableSet.univ g hg]
  have he:actualCenterRealContinuous g=1:=by ext x;rfl
  rw [he,map_one]
#print axioms XuGap.actualCenterDenseOp_eq
#print axioms XuGap.actualCenterProjection_unitConst
#print axioms XuGap.actualCenterProjection_zero
#print axioms XuGap.actualCenterProjection_one
end XuGap
