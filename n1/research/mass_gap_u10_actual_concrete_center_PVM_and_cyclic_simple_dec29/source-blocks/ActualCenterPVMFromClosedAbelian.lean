import XuGap.ActualClosedAbelianGelfandRead
import XuGap.ActualCenterProjectionPVM
import Mathlib.Analysis.CStarAlgebra.Spectrum
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
 (Z:StarSubalgebra ℂ (H→L[ℂ]H)) (hClosed:IsClosed (Z:Set (H→L[ℂ]H)))
 (hComm:∀ x y:Z,x*y=y*x)
 (hZ:∀ z:H→L[ℂ]H,z∈Z↔GraphComm S.resolution.dense (F.fields univ) z)
 (w:ℕ→H) (hw:DenseRange w) (h0: w 0=F.vacuum)
include hZ hClosed hComm hw h0 in
/-- A closed concrete original graph center, with proven commutativity
and same dense physical H roster, constructs a literal central PVM and
its simple-function cyclic source. No independent center spectrum or
PVM assumption. Instantiating Z with the actual original GraphComm
closed star algebra yields the original U10 center. -/
theorem actualCenterPVMFromClosedAbelian :
    ∃ X:Type,∃ m:MeasurableSpace X, letI:=m
      ∃ p:Set X→H→L[ℂ]H,ActualCentralPVM (F:=F) p∧ActualCentralPVMCyclicSimple (F:=F) p:=by
  letI:CommCStarAlgebra Z:=actualClosedAbelianCStar Z hClosed hComm
  let G:=@gelfandStarTransform Z (actualClosedAbelianCStar Z hClosed hComm)
  let X:=WeakDual.characterSpace ℂ Z
  letI:MeasurableSpace X:=borel X
  letI:BorelSpace X:=⟨rfl⟩
  let T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H):=actualCenterGelfandReadGeneric G Z.subtype
  have hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖:=fun f=>NonUnitalStarAlgHom.norm_apply_le T f
  have hGraph(f:C(X,ℂ)):GraphComm S.resolution.dense (F.fields univ) (T f):=
    (hZ _).1 (G.symm f).property
  have honto:∀ z:H→L[ℂ]H,GraphComm S.resolution.dense (F.fields univ) z→∃ f:C(X,ℂ),T f=z:=by
    intro z hz
    let y:Z:=⟨z,(hZ z).2 hz⟩
    refine ⟨G y,?_⟩
    change ((G.symm (G y):Z):(H→L[ℂ]H))=z
    rw [G.symm_apply_apply]
  refine ⟨X,inferInstance,actualCenterProjection T hT w hw,?_ ,?_⟩
  · exact actualCenterProjectionPVM T hT w hw F hGraph
  · exact actualCenterProjection_cyclicSimple T hT w hw F honto 0 h0
#print axioms XuGap.actualCenterPVMFromClosedAbelian
end XuGap
