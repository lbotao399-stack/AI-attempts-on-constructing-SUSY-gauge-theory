import XuGap.ActualStationaryReflectedPositive948
import XuGap.ActualMagneticGraphProjector

/-! Correct ORIGINAL positive graph to native negative graph
registration via LITERAL reflected physical unitary, not particle-
hole adjoint. The transformed raw field is exactly inverse pull;
pull of graphC is original positive graphC. -/
noncomputable section
namespace XuGap.ActualStationaryReflectedGraphRegistration948
open scoped Matrix BigOperators
open Matrix
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op Config)
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeSpectralProjection
open XuGap.ActualMagneticGraphProjector XuGap.ActualMagneticGraphBound
open XuGap.ActualStationaryReflectedPullSeries948 XuGap.ActualStationaryReflectedPositive948
variable {n:ℕ} [NeZero n]

def pushMatrix (G:Op n):Matrix (FullIndex n) (FullIndex n) ℂ:=fun a b=>
  let i:=(nativeSlot n).symm a
  let j:=(nativeSlot n).symm b
  star (spinPhase i.2.1)*G i j*spinPhase j.2.1

theorem pull_push (G:Op n):pullMatrix (pushMatrix G)=G:=by
  ext i j
  unfold pullMatrix pushMatrix
  simp only [Equiv.symm_apply_apply]
  have hi:spinPhase i.2.1*star (spinPhase i.2.1)=1:=by rw [mul_comm,phase_star]
  have hj:spinPhase j.2.1*star (spinPhase j.2.1)=1:=by rw [mul_comm,phase_star]
  calc
    _=(spinPhase i.2.1*star (spinPhase i.2.1))*G i j*
      (spinPhase j.2.1*star (spinPhase j.2.1)):=by ring
    _=_:=by rw [hi,hj,one_mul,mul_one]

theorem push_pull (B:Matrix (FullIndex n) (FullIndex n) ℂ):pushMatrix (pullMatrix B)=B:=by
  ext a b
  unfold pushMatrix pullMatrix
  simp only [Equiv.apply_symm_apply]
  let i:=(nativeSlot n).symm a
  let j:=(nativeSlot n).symm b
  change star (spinPhase i.2.1)*(spinPhase i.2.1*B a b*star (spinPhase j.2.1))*spinPhase j.2.1=_
  calc
    _=(star (spinPhase i.2.1)*spinPhase i.2.1)*B a b*(star (spinPhase j.2.1)*spinPhase j.2.1):=by ring
    _=_:=by rw [phase_star,phase_star,one_mul,mul_one]

theorem push_norm (G:Op n) (a b:FullIndex n):
    ‖pushMatrix G a b‖=‖G ((nativeSlot n).symm a) ((nativeSlot n).symm b)‖:=by
  simp [pushMatrix,norm_mul,phase_norm]

theorem pull_graph (P G:Matrix (FullIndex n) (FullIndex n) ℂ):
    pullMatrix (graphC P G)=graphC (pullMatrix P) (pullMatrix G) := by
  unfold graphC
  rw [pull_mul,pull_mul,pull_sub',pull_one']

theorem original_positive_graph_native (k:ℕ) (A:Config n) (δ:ℝ) (hδ:0≤δ)
    (h:loops A δ) (hq:loss δ<1) (G:Op n):
    pullMatrix (graphC (occupiedNative k A) (pushMatrix G))=
      graphC (positiveProjection (physicalRaw k A) (physicalRaw_hermitian k A)) G := by
  rw [pull_graph,pull_push,physical_positive_eq_sampled k A δ hδ h hq]
  rfl

end XuGap.ActualStationaryReflectedGraphRegistration948
end
#print axioms XuGap.ActualStationaryReflectedGraphRegistration948.pull_push
#print axioms XuGap.ActualStationaryReflectedGraphRegistration948.push_pull
#print axioms XuGap.ActualStationaryReflectedGraphRegistration948.push_norm
#print axioms XuGap.ActualStationaryReflectedGraphRegistration948.pull_graph
#print axioms XuGap.ActualStationaryReflectedGraphRegistration948.original_positive_graph_native
