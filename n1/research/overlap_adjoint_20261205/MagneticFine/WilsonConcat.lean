import WilsonLift
import WilsonTails

/-!
# Uniform plaquette error for adjoining a single physical step
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

open Finset UnitAddTorus MeasureTheory Filter Topology
open XuGap.MagneticSpin947 (Spin gamma)
open XuGap.MagneticGammaHermitian947 (gammaCLM)
open XuGap.NativeSmoothBandRealDenom947 XuGap.NativeSmoothBandAlias947
open XuGap.NativeSmoothBandAliasSum947 (boxProduct)
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.NativeOverlapGradientSymbol947 XuGap.NativeActualSmoothBand947
open XuGap.ActualNativeTorusLift (Torus circleMap)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeBandHaar (basisSpin haarEntry haarEntry_real)
open XuGap.ActualNativeBandKernel (KOp KOp_basis_entry)
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open XuGap.ActualU1SignScalarU01
variable {p : Fin 4 → ℝ}
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeTorusLift (circleRep circleRep_right)
open XuGap.ActualNativeCenteredReduction (centerReal centerIndex centered_abs)
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot Op)
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativeTorusWeight (torusShift torusShift_add torusShift_zero)
open XuGap.ActualNativeOrderedTransport (orderTransport orderTransport_norm orderTransport_zero)
open XuGap.ActualNativePhysicalSignPath (physicalOrderTransport physicalOrderTransport_color)
variable {n : ℕ} [NeZero n] {A : Config n} {δ : ℝ}
theorem link_eval (A : Config n) (r : Index) (T : SpinMap) (u : LinkFields n) (x : FlatSite n) :
    linkMap A r T u x = spinLift T (orderTransport n (nativeStep A) x r (u (torusShift n x r))) :=
  link_at A r T u x

theorem link_contraction (A : Config n) (r : Index) (T : SpinMap) :
    ‖linkMap A r T‖ ≤ ‖T‖ := link_bound A r T

theorem link_spin (A : Config n) (x : FlatSite n) (r : Index) (T : SpinMap) :
    orderTransport n (nativeStep A) x r * spinLift T =
      spinLift T * orderTransport n (nativeStep A) x r := by
  change physicalOrderTransport n (nativeU A) x r * _ = _ * physicalOrderTransport n (nativeU A) x r
  rw [physicalOrderTransport_color]
  exact (spin_color_commute _ _).symm.eq

theorem link_twice (A : Config n) (r s : Index) (T B : SpinMap) (v : LinkFields n) (x : FlatSite n) :
    linkMap A r T (linkMap A s B v) x =
      spinLift (T*B) ((orderTransport n (nativeStep A) x r *
        orderTransport n (nativeStep A) (torusShift n x r) s) (v (torusShift n x (r+s)))) := by
  rw [link_eval,link_eval,torusShift_add,←ContinuousLinearMap.mul_apply (orderTransport n (nativeStep A) x r)
    (spinLift B),link_spin,ContinuousLinearMap.mul_apply,spinLift_mul,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]

theorem spin_size {E D : FiberMap} (T B : SpinMap) (v : Fiber) {b : ℝ}
    (p : ‖E-D‖ ≤ b) : ‖spinLift (T*B) (E v) - spinLift (T*B) (D v)‖ ≤
    ‖T‖*‖B‖*b*‖v‖ :=
  (lift_chord E D (T*B) v p).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (norm_mul_le T B) ((norm_nonneg _).trans p)) (norm_nonneg _))

theorem link_transport (a : 0 ≤ δ) (t : loops A δ) (x : FlatSite n) (r s : Index) :
    ‖orderTransport n (nativeStep A) x r *
      orderTransport n (nativeStep A) (torusShift n x r) s -
      orderTransport n (nativeStep A) x (r+s)‖ ≤
      (2*δ)*(indexLength r + indexLength s)^2 := by
  rw [←product_distance_op]
  unfold loops around at t
  exact order_distance (nativeStep A) a (native_norm A) (native_cancel A) t x r s

theorem link_error (a : 0 ≤ δ) (t : loops A δ) (r s : Index) (T B : SpinMap)
    (v : LinkFields n) (x : FlatSite n) :
    ‖linkMap A r T (linkMap A s B v) x - linkMap A (r+s) (T*B) v x‖ ≤
      ‖T‖ * ‖B‖ * (2*δ*(indexLength r + indexLength s)^2)*‖v (torusShift n x (r+s))‖ := by
  rw [link_twice,link_eval]
  exact spin_size T B (v (torusShift n x (r+s))) (link_transport a t x r s)

theorem link_end_estimate (r : Index) (P Q : LinkEnd n) {b : ℝ} (h : 0 ≤ b)
    (f : ∀ (v : LinkFields n) x, ‖P v x-Q v x‖ ≤ b*‖v (torusShift n x r)‖) :
    ‖P-Q‖ ≤ b :=
  ContinuousLinearMap.opNorm_le_bound _ h fun v => link_size r v _ h (f v)

theorem link_concat (a : 0 ≤ δ) (t : loops A δ) (r s : Index) (T B : SpinMap) :
    ‖linkMap A r T * linkMap A s B - linkMap A (r+s) (T*B)‖ ≤
      ‖T‖ * ‖B‖ * (2*δ*(indexLength r + indexLength s)^2) := by
  exact link_end_estimate (r+s) _ _ (by positivity) (link_error a t r s T B)

theorem single_concat (a : 0 ≤ δ) (t : loops A δ) (s : Option Step) (z : Index)
    (b : Bool) (F : Torus → SpinMap) :
    ‖linkMap A (stepOf s) (hopping b s) * linkMap A z (mFourierCoeff F z) -
      linkMap A (stepOf s + z) (hopping b s * mFourierCoeff F z)‖ ≤
      (‖hopping b s‖ * (2*δ)) * wordPrice F z := by
  refine (link_concat a t _ _ _ _).trans ?_
  have p := index_nonneg z
  have q := index_nonneg (stepOf s)
  have c := pow_le_pow_left₀ (add_nonneg q p) (add_le_add_right (hop_length s) (indexLength z)) 2
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c
    (by positivity : 0 ≤ 2*δ)) (by positivity)).trans ?_
  unfold wordPrice
  exact le_of_eq (by ring)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.link_eval
#print axioms XuGap.MagneticGrid.link_contraction
#print axioms XuGap.MagneticGrid.link_spin
#print axioms XuGap.MagneticGrid.link_twice
#print axioms XuGap.MagneticGrid.spin_size
#print axioms XuGap.MagneticGrid.link_transport
#print axioms XuGap.MagneticGrid.link_error
#print axioms XuGap.MagneticGrid.link_end_estimate
#print axioms XuGap.MagneticGrid.link_concat
#print axioms XuGap.MagneticGrid.single_concat
