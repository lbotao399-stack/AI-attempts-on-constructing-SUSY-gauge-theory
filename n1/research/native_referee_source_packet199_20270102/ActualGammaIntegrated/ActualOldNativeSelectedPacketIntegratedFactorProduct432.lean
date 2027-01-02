import ActualOldNativeSelectedPacketFactorProduct432
import ActualOldNativeJoinedDensityFiberIntegral432
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.MagneticGrid XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
open Matrix MeasureTheory
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000
variable {n m:ℕ}[NeZero n][NeZero m]{I Key R:Type}
  [Fintype I][DecidableEq I][Fintype Key][DecidableEq Key][Fintype R]
variable (w:Windows I (Link n×Fin 3))(P:Key→ActualOldCurrentReadPacket432 n m I)
variable (L:ℕ)(D:Key→ActualOrdinaryDecoratedRead n m)
variable (hW:∀ k i,i∈actualOldComponentCoordinates432 w (P k).raw (P k).z→
      ∀q∈w.patch i,nativeCenteredParent (m:=m) L q.1.1∈ordinaryOutputCompleteSupport L (D k))
variable [Fintype (actualOrdinaryProjectedComponents D L).ConnectedComponent]
local instance : DecidableEq (actualOrdinaryProjectedComponents D L).ConnectedComponent := Classical.decEq _
variable (A:Rows (Link n×Fin 3) R)(hCov:(w.cov A).PosDef)
variable (f:∀k:Key,(actualOldComponentCoordinates432 w (P k).raw (P k).z→ℝ)→ℂ)
variable (y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)

include hCov hy hβ in
theorem actualOldNativeSelectedPacketIntegratedFactorProduct432:
    let U:=actualOldNativeAllPacketUsed432 w P
    let Cused:=(w.cov A).submatrix (fun i:U=>i.val) (fun i:U=>i.val)
    let p:=actualOldNativeAllPacketUsedComponent432 w P L D
    (∫z:U→ℝ,originalJoinedDensity944 (y⁻¹•Cused⁻¹) β z*
      actualOldNativeFullSelectedPacketProduct432 w P f z)=
    ∏c:(actualOrdinaryProjectedComponents D L).ConnectedComponent,
      ∫z:{i:U // p i=c}→ℝ,
        originalJoinedDensity944 (y⁻¹•((Cused.toSquareBlock p c)⁻¹)) β z*
          actualOldNativeLocalSelectedPacketProduct432 w P L D hW f c z:=by
  classical
  intro U Cused p
  simp_rw [actualOldNativeFullSelectedPacketProductExact432 w P L D hW f]
  exact actualOldNativeJoinedDensityFiberIntegral432 p Cused
    (hCov.submatrix Subtype.val_injective)
    (actualOldNativeAllPacketUsedCovNoCross432 w P L D A hW)
    y hy β hβ (actualOldNativeLocalSelectedPacketProduct432 w P L D hW f)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedPacketIntegratedFactorProduct432
