import XuGap.ActualStationaryReflectedPhysicalInput948
import XuGap.ActualStationaryReflectedTerminalCtor948

/-! Literal original positive smooth band and original physical
two-phase graph fields from the same actual native sampledBand.
No independent physical projector or graph is introduced. -/
noncomputable section
namespace XuGap.ActualStationaryReflectedBandFields948
open scoped Matrix BigOperators
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op Config)
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeSpectralProjection
open XuGap.ActualMagneticGraphProjector
open XuGap.ActualStationaryReflectedPositive948
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualStationaryReflectedRoster948 XuGap.ActualStationaryReflectedJet948
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCompleteHistoryCtor948 XuGap.ActualStationaryCompleteTerminalPacket948
open XuGap.ActualStationaryCompleteNativeBand948
open XuGap.ActualStationaryScaledNativeHistory948 XuGap.ActualStationaryHistoryNativeBand948
variable {n:ℕ} [NeZero n] {M L R Hist:Type*} {D:ℝ} {U:Config n}
variable {P:ActualHistory Hist} {h:Hist} {C:ℝ}

theorem original_fields (S:NativeInput (n:=n) (M:=M) (L:=L) (R:=R) P h C)
    (A:Family (Slot n) M L 1) (B:Family (Slot n) M R 2)
    (ha:S.Z.A=pushFamily A) (hb:S.Z.B=pushFamily B)
    (k:ℕ) (p:0≤D) (loop:loops (seam U) (D*(n:ℝ)⁻¹^2))
    (t:nativeTime D (historyPrice (flatHistory P.original) C) n):
    let b:=S.band k p loop t
    let Q:=positiveProjection (physicalRaw k (seam U)) (physicalRaw_hermitian k (seam U))
    b.H=Q ∧ b.C₀=graphC Q (A.read S.Z.u+B.read S.Z.u) ∧ b.width=k := by
  have d:0≤D*(n:ℝ)⁻¹^2:=by positivity
  have hh:=loss_ready t
  have q:loss (D*(n:ℝ)⁻¹^2)<1:=by linarith
  have g:=S.fields k p loop t
  change (S.band k p loop t).H=sampledH k (seam U) ∧
    (S.band k p loop t).C₀=pullMatrix (graphC (occupiedNative k (seam U)) (S.Z.A.read S.Z.u+S.Z.B.read S.Z.u)) ∧
    (S.band k p loop t).width=k at g
  rw [ha,hb,pushFamily_read,pushFamily_read,←push_add,original_positive_graph_native k (seam U) _ d loop q] at g
  rw [←physical_positive_eq_sampled k (seam U) _ d loop q] at g
  exact g

end XuGap.ActualStationaryReflectedBandFields948
end
#print axioms XuGap.ActualStationaryReflectedBandFields948.original_fields
