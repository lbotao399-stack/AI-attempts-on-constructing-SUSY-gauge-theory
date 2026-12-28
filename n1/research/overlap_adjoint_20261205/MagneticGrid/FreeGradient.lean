import FlatKernel

/-!
# Gradient bound for the actual free word at every odd width
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.NativeFourier947 XuGap.NativeFourierParseval947 XuGap.NativeFourierGradient947
open XuGap.NativeSmoothBandGradient947
open XuGap.MagneticSpin947 (Spin gamma)
open XuGap.MagneticGammaHermitian947 (gammaLI gammaCLM)
open XuGap.NativeSmoothBandSpin947
variable {n : ℕ} [NeZero n]
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativeBandKernel (KOp)
open XuGap.NativeActualSmoothBand947 (smoothBandOperator)
open XuGap.NativeFourierInverse947 (transform_inverse)

open XuGap.NativeSmoothBandAliasSum947 (axisSum)
def freeCost : ℝ :=
  Real.sqrt (16*Real.pi^2+16*(Real.pi^2/2+128*Real.pi^2*axisSum^4)^2)

theorem freeCost_nonneg : 0 ≤ freeCost := Real.sqrt_nonneg _

theorem smooth_periodic (m : ℕ) (u : FlatGrid n) :
    asSite (fullWord (flatSteps n) m u) = smoothFreeNative m (asSite u) := by
  funext x
  have e (k : FlatSite n) : transform (asSite (fullWord (flatSteps n) m u)) k =
      smoothBandOperator m (centeredMomentum k) (transform (asSite u) k) := mode_word m u k
  have p := XuGap.NativeFourierInverse947.inverse_transform (asSite (fullWord (flatSteps n) m u)) x
  rw [←p]
  unfold smoothFreeNative
  rw [funext e]

theorem free_gradient (m : ℕ) (i : Fin 4) (u : FlatGrid n) :
    ‖delta (flatSteps n i) u‖ ≤ freeCost * ‖fullWord (flatSteps n) m u‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg freeCost_nonneg (norm_nonneg _))
  rw [mul_pow,freeCost,Real.sq_sqrt (by positivity),PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  have e (x : FlatSite n) : delta (flatSteps n i) u x = forwardDifference (asSite u) i x := by
    rw [delta,PiLp.sub_apply,flat_apply]
    rfl
  have q := smooth_free_native_gradient m (asSite u)
  rw [←smooth_periodic] at q
  simp_rw [e]
  exact (single_le_sum (f:=fun j : Fin 4 => ∑ x, ‖forwardDifference (asSite u) j x‖^2)
    (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ i)).trans q

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.freeCost_nonneg
#print axioms XuGap.MagneticGrid.smooth_periodic
#print axioms XuGap.MagneticGrid.free_gradient
