import XuGap.ActualCenterProjectionUnion
import XuGap.ActualCenterProjectionMeet
import XuGap.ActualCenterProjectionCentral
import XuGap.ActualCommonRNScalarGround
import XuGap.ActualCenterComplexSimpleDensity
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace XuGap
variable {H X ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖)
 (w:ℕ→H) (hw:DenseRange w)
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
 (hGraph:∀ f:C(X,ℂ),GraphComm S.resolution.dense (F.fields univ) (T f))
local notation "p" => actualCenterProjection T hT w hw
include hGraph in
/-- Actual spectral projection construction from a literal center
continuous read. Every required PVM law arises from the same original
strong/measure construction. -/
theorem actualCenterProjectionPVM:ActualCentralPVM (F:=F) p where
  zero:=actualCenterProjection_zero T hT w hw
  one:=actualCenterProjection_one T hT w hw
  adjoint:=actualCenterProjection_adjoint T hT w hw
  meet:=fun A B hA hB=>actualCenterProjection_meet T hT w hw A B hA hB
  union:=fun A hA hD u=>actualCenterProjection_union T hT w hw A hA hD u
  graph:=actualCenterProjection_graph T hT w hw F hGraph
variable (honto:∀ Z:H→L[ℂ]H,GraphComm S.resolution.dense (F.fields univ) Z→
  ∃ f:C(X,ℂ),T f=Z)
 (i0:ℕ) (hi0:w i0=F.vacuum)
include honto hi0 in
theorem actualCenterProjection_cyclicSimple:ActualCentralPVMCyclicSimple (F:=F) p:=by
  intro Z hZ
  obtain ⟨f,hf⟩:=honto Z hZ
  have h:=actualCenterComplexSimpleDensity T hT w hw (F.vacuum:H) i0 hi0 f
  rw [hf] at h
  have he:actualCenterSimpleSpan T hT w hw (F.vacuum:H)=
      LinearMap.range (actualRNGroundEval (F:=F) p):=by
    unfold actualCenterSimpleSpan actualRNGroundEval
    rw [Finsupp.range_linearCombination]
  rw [he] at h
  exact h
#print axioms XuGap.actualCenterProjectionPVM
#print axioms XuGap.actualCenterProjection_cyclicSimple
end XuGap
