import WilsonCost

/-!
# The radial step with both ordered Wilson factors retained
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
set_option maxHeartbeats 1300000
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
variable {F G : Torus → SpinMap} {r : ℕ}
    (a : 0 ≤ δ) (t : loops A δ) (c : Continuous F) (h : withinRadius F r)
def liftedSlack (A : Config n) : LinkEnd n :=
  1 - (1/256:ℂ) • (liftWilson A false * liftWilson A true)

def doubleCost := (1/256:ℝ) * (hopCost false * hopCost true + hopCost false) * 2

theorem double_nonneg : 0 ≤ doubleCost := by
  have := hop_nonneg false
  have := hop_nonneg true
  unfold doubleCost
  positivity

theorem left_error (P T S D : LinkEnd n) :
    ‖P*T-D‖ ≤ ‖P‖ * ‖T-S‖ + ‖P*S-D‖ :=
  (norm_sub_le_norm_sub_add_norm_sub (P*T) (P*S) D).trans
    (add_le_add (by rw [←mul_sub]; exact norm_mul_le _ _) le_rfl)

theorem double_step (P Q X Y D : LinkEnd n)
    {p u v : ℝ} (c : ‖P‖ ≤ p) (a : ‖Q*X-Y‖ ≤ u) (e : ‖P*Y-D‖ ≤ v) :
    ‖(1 - (1/256:ℂ) • (P*Q))*X - (X - (1/256:ℂ) • D)‖ ≤ (1/256:ℝ)*(p*u + v) := by
  rw [sub_mul,one_mul,smul_mul_assoc,mul_assoc,sub_sub_sub_cancel_left,norm_sub_rev,
    ←smul_sub (1/256:ℂ) (P * (Q*X)) D]
  refine (norm_smul_le (1/256:ℂ) (P * (Q*X) - D)).trans ?_
  rw [norm_div,norm_one,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left ((left_error P (Q*X) Y D).trans
    (add_le_add (mul_le_mul c a (norm_nonneg _) ((norm_nonneg _).trans c)) e)) (by norm_num)

include a t in
theorem double_cost (j : ℕ) :
    ‖liftedSlack A * liftSymbol A (radialPower j) - liftSymbol A (radialPower (j+1))‖ ≤
      doubleCost * δ * layerPrice j := by
  rw [lift_radial]
  have q := mult_cost a t (signed_cont j) (signed_support j) false (signed_price j)
  have w := double_step (liftWilson A false) (liftWilson A true)
    (liftSymbol A (radialPower j)) (liftSymbol A (signedPower j))
    (liftSymbol A (fun x => fourierWilson false x * signedPower j x))
    (lift_wilson_bound A false) (lift_signed a t j) q
  refine w.trans ?_
  unfold doubleCost
  exact le_of_eq (by ring)

def radialError (A : Config n) (j : ℕ) :=
  ‖liftedSlack A ^ j - liftSymbol A (radialPower j)‖

theorem radial_initial (A : Config n) : radialError A 0 = 0 := by
  rw [radialError,pow_zero,lift_unit,sub_self,norm_zero]

include a t in
theorem radial_recur (b : ‖liftedSlack A‖ ≤ 1023/1024) (j : ℕ) :
    radialError A (j+1) ≤ (1023/1024)*radialError A j + doubleCost * δ * layerPrice j := by
  rw [radialError,pow_succ']
  have v := left_error (liftedSlack A) (liftedSlack A ^ j) (liftSymbol A (radialPower j))
    (liftSymbol A (radialPower (j+1)))
  exact v.trans
    (add_le_add (mul_le_mul_of_nonneg_right b (norm_nonneg (liftedSlack A ^ j - liftSymbol A (radialPower j)))) (double_cost a t j))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.double_nonneg
#print axioms XuGap.MagneticGrid.left_error
#print axioms XuGap.MagneticGrid.double_step
#print axioms XuGap.MagneticGrid.double_cost
#print axioms XuGap.MagneticGrid.radial_initial
#print axioms XuGap.MagneticGrid.radial_recur
