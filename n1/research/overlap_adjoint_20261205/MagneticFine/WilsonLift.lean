import WilsonWindow

/-!
# Parallel transport of one spin coefficient at every translated endpoint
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
abbrev LinkFields (n : ℕ) [NeZero n] := Grid (FlatSite n) Fiber
abbrev LinkEnd (n : ℕ) [NeZero n] := LinkFields n →L[ℂ] LinkFields n

def linkTerm (A : Config n) (z : Index) (B : SpinMap) : LinkEnd n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => asSite.symm fun x =>
        spinLift B (orderTransport n (nativeStep A) x z (v (torusShift n x z)))
      map_add' := by
        intro u v
        apply PiLp.ext
        intro x
        change spinLift B (orderTransport n (nativeStep A) x z ((u+v) (torusShift n x z))) = _
        rw [PiLp.add_apply,map_add,map_add]
        rfl
      map_smul' := by
        intro a v
        apply PiLp.ext
        intro x
        change spinLift B (orderTransport n (nativeStep A) x z ((a • v) (torusShift n x z))) = _
        rw [PiLp.smul_apply,map_smul,map_smul]
        rfl }

theorem link_at (A : Config n) (z : Index) (B : SpinMap) (v : LinkFields n) (x : FlatSite n) :
    linkTerm A z B v x = spinLift B (orderTransport n (nativeStep A) x z (v (torusShift n x z))) := rfl

theorem link_size (z : Index) (u v : LinkFields n) {t : ℝ} (a : 0 ≤ t)
    (h : ∀ x, ‖v x‖ ≤ t*‖u (torusShift n x z)‖) : ‖v‖ ≤ t*‖u‖ := by
  let σ := Equiv.addRight (fun i => (z i : ZMod n))
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,
    ←Equiv.sum_comp σ (fun x => ‖u x‖^2),mul_sum]
  exact sum_le_sum fun x _ => (pow_le_pow_left₀ (norm_nonneg _) (h x) 2).trans_eq
    (mul_pow _ _ _)

theorem link_bound (A : Config n) (z : Index) (B : SpinMap) : ‖linkTerm A z B‖ ≤ ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply link_size z v _ (norm_nonneg _)
  intro x
  rw [link_at]
  refine ((spinLift B).le_opNorm _).trans
    (mul_le_mul (spinLift_norm B) ?_ (norm_nonneg _) (norm_nonneg _))
  let T := orderTransport n (nativeStep A) x z
  exact (T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (orderTransport_norm n _ (native_norm A) x z))

def linkMap (A : Config n) (z : Index) : SpinMap →L[ℂ] LinkEnd n :=
  LinearMap.toContinuousLinearMap
    { toFun := linkTerm A z
      map_add' := by
        intro B C
        apply ContinuousLinearMap.ext
        intro v
        apply PiLp.ext
        intro x
        simp only [ContinuousLinearMap.add_apply,PiLp.add_apply,link_at,spinLift_add]
      map_smul' := by
        intro d B
        apply ContinuousLinearMap.ext
        intro v
        apply PiLp.ext
        intro x
        simp only [ContinuousLinearMap.smul_apply,PiLp.smul_apply,link_at,spinLift_smul,RingHom.id_apply] }

theorem link_zero (A : Config n) : linkMap A 0 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  rw [show linkMap A 0 1 = linkTerm A 0 1 from rfl,link_at,orderTransport_zero,torusShift_zero,
    spinLift_one]
  rfl

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.link_at
#print axioms XuGap.MagneticGrid.link_size
#print axioms XuGap.MagneticGrid.link_bound
#print axioms XuGap.MagneticGrid.link_zero
