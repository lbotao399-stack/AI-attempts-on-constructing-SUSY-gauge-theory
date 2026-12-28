import WilsonWindow

/-!
# A finite sixth moment for the full expansion of the Wilson sign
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
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
def layerPrice (j : ℕ) := windowCost (2*j+1) * ((1+wilsonSize) * (255/256:ℝ)^j)

theorem layer_positive (j : ℕ) : 0 < layerPrice j := by
  have a := window_pos (2*j+1)
  have b := wilson_nonneg
  unfold layerPrice
  positivity

theorem layer_summable : Summable layerPrice := by
  let r : ℝ := 255/256
  have a : 0 < r := by unfold r; norm_num
  have s := summable_pow_mul_geometric_of_norm_lt_one 6
    (show ‖r‖ < 1 by rw [Real.norm_of_nonneg a.le];unfold r;norm_num)
  have t := (summable_nat_add_iff 1).mpr s
  refine Summable.of_nonneg_of_le (fun j => (layer_positive j).le) (fun j => ?_)
    (t.mul_left (4^4 * 2^2 * (1+wilsonSize)/r))
  have f : 2*(↑(2*j+1:ℕ):ℝ)+1 ≤ 4*(j+1:ℝ) := by push_cast; linarith
  have u := wilson_nonneg
  have q := pow_le_pow_left₀ (by positivity) f 4
  unfold layerPrice windowCost
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q (sq_nonneg _))
    (by positivity : 0 ≤ (1+wilsonSize)*(255/256:ℝ)^j)).trans ?_
  change _ * ((1+wilsonSize)*r^j) ≤ _ * ((↑(j+1:ℕ):ℝ)^6 * r^(j+1))
  push_cast
  rw [pow_succ]
  exact le_of_eq (by field_simp;ring)

def wordPrice (F : Torus → SpinMap) (z : Index) :=
  (1+indexLength z)^2*‖mFourierCoeff F z‖

theorem radial_price (j : ℕ) : (∑' z, wordPrice (radialPower j) z) ≤ layerPrice j := by
  have s : withinRadius (radialPower j) (2*j+1) :=
    fun z e => radial_support j z (lt_of_le_of_lt (by norm_cast;omega) e)
  exact window_estimate s (fun x => (radial_decay j x).trans
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right wilson_nonneg)))

theorem signed_price (j : ℕ) : (∑' z, wordPrice (signedPower j) z) ≤ layerPrice j :=
  window_estimate (signed_support j) fun x => (signed_decay j x).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))

theorem sum_by_layer (f : ℕ → Index → ℝ) (p : ∀ j z, 0 ≤ f j z)
    (s : ∀ j, Summable (f j)) (b : ∀ j, (∑' z, f j z) ≤ layerPrice j) :
    Summable (fun u : ℕ × Index => f u.1 u.2) := by
  apply (summable_prod_of_nonneg (f:=fun u : ℕ × Index => f u.1 u.2)
    (fun u => p u.1 u.2)).mpr
  exact ⟨s,Summable.of_nonneg_of_le (fun j => tsum_nonneg (p j)) b layer_summable⟩

theorem signed_double :
    Summable (fun u : ℕ × Index => wordPrice (signedPower u.1) u.2) :=
  sum_by_layer (fun j => wordPrice (signedPower j))
    (fun j z => mul_nonneg (sq_nonneg (1+indexLength z))
      (norm_nonneg (mFourierCoeff (signedPower j) z)))
    (fun j => window_finite (signed_support j)) signed_price

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.layer_positive
#print axioms XuGap.MagneticGrid.layer_summable
#print axioms XuGap.MagneticGrid.radial_price
#print axioms XuGap.MagneticGrid.signed_price
#print axioms XuGap.MagneticGrid.sum_by_layer
#print axioms XuGap.MagneticGrid.signed_double
