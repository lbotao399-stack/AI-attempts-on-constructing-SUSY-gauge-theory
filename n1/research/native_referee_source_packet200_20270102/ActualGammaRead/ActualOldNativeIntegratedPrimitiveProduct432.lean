import ActualOldNativePrimitiveVertexFactor432
import ActualOldNativeSelectedPacketIntegratedFactorProduct432
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.MagneticGrid XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
open Matrix MeasureTheory
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000
variable {n m:ℕ}[NeZero n][NeZero m]{I Key R Prim:Type}
  [Fintype I][DecidableEq I][Fintype Key][DecidableEq Key][Fintype R][Fintype Prim]
variable (w:Windows I (Link n×Fin 3))(P:Key→ActualOldCurrentReadPacket432 n m I)
variable (L:ℕ)(D:Key→ActualOrdinaryDecoratedRead n m)
variable (hW:∀ k i,i∈actualOldComponentCoordinates432 w (P k).raw (P k).z→
      ∀q∈w.patch i,nativeCenteredParent (m:=m) L q.1.1∈ordinaryOutputCompleteSupport L (D k))
variable [Fintype (actualOrdinaryProjectedComponents D L).ConnectedComponent]
local instance : DecidableEq (actualOrdinaryProjectedComponents D L).ConnectedComponent := Classical.decEq _
variable (A:Rows (Link n×Fin 3) R)(hCov:(w.cov A).PosDef)
variable (keyOf:Prim→Key)
variable (v:Prim→(actualOldNativeAllPacketUsed432 w P→ℝ)→ℂ)
variable (hRead:∀q z z',(∀i:actualOldComponentCoordinates432 w (P (keyOf q)).raw (P (keyOf q)).z,
      z (actualOldNativeVertexUsedEmbedding432 w P (keyOf q) i)=
      z' (actualOldNativeVertexUsedEmbedding432 w P (keyOf q) i))→v q z=v q z')
variable (payload:(actualOldNativeAllPacketUsed432 w P→ℝ)→ℂ)(sign:ℂ)
variable (hPayload:∀z,payload z=sign*(∏q:Prim,v q z))
variable (y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)

include hCov hRead hPayload hy hβ in
theorem actualOldNativeIntegratedPrimitiveProduct432:
    let U:=actualOldNativeAllPacketUsed432 w P
    let Cused:=(w.cov A).submatrix (fun i:U=>i.val) (fun i:U=>i.val)
    let p:=actualOldNativeAllPacketUsedComponent432 w P L D
    let f:=actualOldNativePrimitiveVertexFactor432 w P keyOf v
    (∫z:U→ℝ,originalJoinedDensity944 (y⁻¹•Cused⁻¹) β z*payload z)=
      sign * ∏c:(actualOrdinaryProjectedComponents D L).ConnectedComponent,
        ∫z:{i:U // p i=c}→ℝ,
          originalJoinedDensity944 (y⁻¹•((Cused.toSquareBlock p c)⁻¹)) β z*
            actualOldNativeLocalSelectedPacketProduct432 w P L D hW f c z:=by
  classical
  intro U Cused p f
  have he:∀z:U→ℝ,originalJoinedDensity944 (y⁻¹•Cused⁻¹) β z*payload z=
      sign*(originalJoinedDensity944 (y⁻¹•Cused⁻¹) β z*
        actualOldNativeFullSelectedPacketProduct432 w P f z):=by
    intro z
    rw [hPayload z,actualOldNativePrimitiveVertexProductExact432 w P keyOf v hRead z]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  exact congrArg (fun x=>sign*x)
    (actualOldNativeSelectedPacketIntegratedFactorProduct432 w P L D hW A hCov f y hy β hβ)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeIntegratedPrimitiveProduct432
