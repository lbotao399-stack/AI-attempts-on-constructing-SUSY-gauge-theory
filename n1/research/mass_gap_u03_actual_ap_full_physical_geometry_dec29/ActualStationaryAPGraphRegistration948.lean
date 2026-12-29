import XuGap.ActualStationaryAPPhysicalProjection948
import XuGap.ActualStationaryReflectedGraphRegistration948

/-! Actual original AP graph receiver with absolute endpoint cut.
Takes the SAME original AP raw G, not a separately chosen native
G or periodic approximation. All actual generated-history inputs
remain necessary; this theorem is exact coordinate registration. -/
noncomputable section
namespace XuGap.ActualStationaryAPGraphRegistration948
open scoped Matrix BigOperators
open Matrix
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op Config)
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeSpectralProjection
open XuGap.ActualMagneticGraphProjector
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualStationaryAPCutMatrix948
open XuGap.ActualStationaryAPPhysicalProjection948 XuGap.ActualStationaryAPPhysicalKernel948
variable {n:ℕ} [NeZero n]

def apPull (ap:Fin 4→Bool) (G:Matrix (FullIndex n) (FullIndex n) ℂ):Op n:=cutMatrix ap (pullMatrix G)
def apPush (ap:Fin 4→Bool) (G:Op n):Matrix (FullIndex n) (FullIndex n) ℂ:=pushMatrix (cutMatrix ap G)

theorem ap_pull_push (ap:Fin 4→Bool) (G:Op n):apPull ap (apPush ap G)=G:=by
  unfold apPull apPush
  rw [pull_push,cut_involutive]

theorem ap_push_pull (ap:Fin 4→Bool) (G:Matrix (FullIndex n) (FullIndex n) ℂ):
    apPush ap (apPull ap G)=G:=by
  unfold apPush apPull
  rw [cut_involutive,push_pull]

theorem ap_pull_norm (ap:Fin 4→Bool) (A:Matrix (FullIndex n) (FullIndex n) ℂ) (i j:Slot n):
    ‖apPull ap A i j‖=‖A (nativeSlot n i) (nativeSlot n j)‖:=by
  unfold apPull
  rw [cut_norm,pull_norm]

theorem ap_push_norm (ap:Fin 4→Bool) (A:Op n) (i j:FullIndex n):
    ‖apPush ap A i j‖=‖A ((nativeSlot n).symm i) ((nativeSlot n).symm j)‖:=by
  unfold apPush
  rw [push_norm,cut_norm]

theorem ap_cut_graph (ap:Fin 4→Bool) (H G:Op n):
    cutMatrix ap (graphC H G)=graphC (cutMatrix ap H) (cutMatrix ap G):=by
  unfold graphC
  rw [cut_mul,cut_mul,cut_sub,cut_one]

theorem ap_pull_graph (ap:Fin 4→Bool) (H G:Matrix (FullIndex n) (FullIndex n) ℂ):
    apPull ap (graphC H G)=graphC (apPull ap H) (apPull ap G):=by
  unfold apPull
  rw [pull_graph,ap_cut_graph]

theorem actual_ap_graph_registration (ap:Fin 4→Bool) (k:ℕ) (A:Config n) (δ:ℝ)
    (hδ:0≤δ) (h:loops A δ) (hq:loss δ<1) (G:Op n):
    apPull ap (graphC (apOccupiedNative ap k A) (apPush ap G))=
      graphC (positiveProjection (apPhysicalRaw ap k A) (ap_raw_hermitian ap k A)) G:=by
  rw [ap_pull_graph,ap_pull_push,ap_positive_eq_reflected_native ap k A δ hδ h hq]
  rfl

end XuGap.ActualStationaryAPGraphRegistration948
end
#print axioms XuGap.ActualStationaryAPGraphRegistration948.ap_pull_push
#print axioms XuGap.ActualStationaryAPGraphRegistration948.ap_push_pull
#print axioms XuGap.ActualStationaryAPGraphRegistration948.ap_pull_norm
#print axioms XuGap.ActualStationaryAPGraphRegistration948.ap_push_norm
#print axioms XuGap.ActualStationaryAPGraphRegistration948.actual_ap_graph_registration
