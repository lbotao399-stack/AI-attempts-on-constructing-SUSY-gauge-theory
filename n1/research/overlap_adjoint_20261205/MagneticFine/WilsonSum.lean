import WilsonRadial

/-!
# Summing the radial recursion before taking the absolute sign series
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
variable {F G : Torus → SpinMap} {r : ℕ}
    (a : 0 ≤ δ) (t : loops A δ) (c : Continuous F) (h : withinRadius F r)
theorem consume_slack {f : ℕ → ℝ} (p : ∀ j, 0 ≤ f j) (h : f 0 = 0) {b : ℝ} (a : 0 ≤ b)
    (t : ∀ j, f (j+1) ≤ (1023/1024)*f j + b*layerPrice j) :
    Summable f ∧ (∑' j, f j) ≤ 1024 * b * ∑' j, layerPrice j := by
  have u (m : ℕ) : ∑ j ∈ range m, f j ≤ 1024*b*∑' j, layerPrice j := by
    have z := sum_le_sum (s:=range m) (fun j _ => t j)
    rw [sum_add_distrib,←mul_sum,←mul_sum] at z
    have s := sum_range_succ' f m
    rw [sum_range_succ] at s
    have e := mul_le_mul_of_nonneg_left (layer_summable.sum_le_tsum (range m)
      (fun j _ => (layer_positive j).le)) a
    linarith only [h,e,z,p m,s]
  exact ⟨summable_of_sum_range_le p u,Real.tsum_le_of_sum_range_le p u⟩

include a t in
theorem radial_total (b : ‖liftedSlack A‖ ≤ 1023/1024) :
    Summable (radialError A) ∧
    (∑' j, radialError A j) ≤ 1024 * (doubleCost*δ) * ∑' j, layerPrice j :=
  consume_slack (f:=radialError A)
    (fun j => norm_nonneg (liftedSlack A ^ j - liftSymbol A (radialPower j))) (radial_initial A)
    (mul_nonneg double_nonneg a) (radial_recur a t b)

def signedError (A : Config n) (j : ℕ) :=
  ‖liftWilson A true * liftedSlack A ^ j - liftSymbol A (signedPower j)‖

include a t in
theorem signed_error_le (j : ℕ) :
    signedError A j ≤ hopCost true * radialError A j + hopCost true*(2*δ)*layerPrice j :=
  (left_error (liftWilson A true) (liftedSlack A ^ j) (liftSymbol A (radialPower j))
    (liftSymbol A (signedPower j))).trans
    (add_le_add (mul_le_mul_of_nonneg_right (lift_wilson_bound A true) (norm_nonneg _))
      (lift_signed a t j))

def seriesCost := (hopCost true * (1024 * doubleCost) + hopCost true*2) * ∑' j, layerPrice j

theorem series_nonneg : 0 ≤ seriesCost := by
  have p := hop_nonneg true
  have q := double_nonneg
  have r := tsum_nonneg (fun j => (layer_positive j).le)
  unfold seriesCost
  positivity

include a t in
theorem signed_total (b : ‖liftedSlack A‖ ≤ 1023/1024) :
    Summable (signedError A) ∧ (∑' j, signedError A j) ≤ seriesCost * δ := by
  obtain ⟨u,v⟩ := radial_total a t b
  have e := (u.mul_left (hopCost true)).hasSum.add
    ((layer_summable.mul_left (hopCost true * (2*δ))).hasSum)
  have m : Summable (signedError A) := Summable.of_nonneg_of_le
    (fun j => norm_nonneg (liftWilson A true * liftedSlack A ^ j - liftSymbol A (signedPower j)))
    (signed_error_le a t) e.summable
  refine ⟨m,(m.tsum_le_tsum (signed_error_le a t) e.summable).trans ?_⟩
  rw [e.tsum_eq,tsum_mul_left,tsum_mul_left]
  refine (add_le_add (mul_le_mul_of_nonneg_left v (hop_nonneg true)) le_rfl).trans ?_
  unfold seriesCost
  exact le_of_eq (by ring)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.consume_slack
#print axioms XuGap.MagneticGrid.radial_total
#print axioms XuGap.MagneticGrid.signed_error_le
#print axioms XuGap.MagneticGrid.series_nonneg
#print axioms XuGap.MagneticGrid.signed_total
