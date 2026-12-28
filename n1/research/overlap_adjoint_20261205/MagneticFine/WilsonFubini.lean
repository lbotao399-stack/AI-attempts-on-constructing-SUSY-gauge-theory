import WilsonCost

/-!
# Absolute exchange of path displacements and the inverse square root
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
def signDouble (A : Config n) (u : ℕ × Index) :=
  (signCoeff u.1:ℂ) • linkMap A u.2 (mFourierCoeff (signedPower u.1) u.2)

theorem sign_double_sum (A : Config n) : Summable (signDouble A) := by
  refine signed_double.of_norm_bounded _ (fun u => ?_)
  let X := linkMap A u.2 (mFourierCoeff (signedPower u.1) u.2)
  have h := (norm_smul_le (signCoeff u.1:ℂ) X).trans
    (mul_le_of_le_one_left (norm_nonneg X) (signCoeff_norm u.1))
  refine h.trans ((link_contraction A u.2 (mFourierCoeff (signedPower u.1) u.2)).trans ?_)
  exact le_mul_of_one_le_left (norm_nonneg _) (by nlinarith [index_nonneg u.2])

theorem sign_by_path (A : Config n) (z : Index) :
    HasSum (fun j => signDouble A (j,z)) (linkMap A z (mFourierCoeff normSeries z)) := by
  have e := (linkMap A z).hasSum (coeff_series z)
  simpa only [map_smul,signDouble] using e

theorem sign_by_layer (A : Config n) (j : ℕ) :
    HasSum (fun z => signDouble A (j,z)) ((signCoeff j:ℂ) • liftSymbol A (signedPower j)) :=
  (lift_series (signed_support j) A).const_smul _

theorem lifted_series (A : Config n) :
    HasSum (fun j => (signCoeff j:ℂ) • liftSymbol A (signedPower j)) (liftSymbol A normSeries) := by
  have u := (sign_double_sum A).hasSum
  have v := (Equiv.prodComm Index ℕ).hasSum_iff.mpr u
  have w := v.prod_fiberwise (sign_by_path A)
  unfold liftSymbol
  rw [w.tsum_eq]
  exact u.prod_fiberwise (sign_by_layer A)

theorem lifted_paths (A : Config n) :
    HasSum (fun z => linkMap A z (mFourierCoeff normSeries z)) (liftSymbol A normSeries) :=
  ((sign_double_sum A).prod_symm.hasSum.prod_fiberwise (sign_by_path A)).summable.hasSum

theorem physical_series (A : Config n) :
    HasSum (fun z => linkMap A z (KOp 0 z))
      ((1/2:ℂ) • (1 + (1/16:ℂ) • liftSymbol A normSeries)) := by
  have e : HasSum (fun z => linkMap A z (if z=0 then 1 else 0)) 1 := by
    have u := lift_series (radial_support 0) A
    rw [lift_unit,show radialPower 0 = fun _ => (1:SpinMap) by funext x;rw [radialPower,pow_zero]] at u
    simpa only [spin_coeff_unit] using u
  simp only [kernel_split,map_smul,map_add]
  exact (e.add ((lifted_paths A).const_smul _)).const_smul _

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.sign_double_sum
#print axioms XuGap.MagneticGrid.sign_by_path
#print axioms XuGap.MagneticGrid.sign_by_layer
#print axioms XuGap.MagneticGrid.lifted_series
#print axioms XuGap.MagneticGrid.lifted_paths
#print axioms XuGap.MagneticGrid.physical_series
