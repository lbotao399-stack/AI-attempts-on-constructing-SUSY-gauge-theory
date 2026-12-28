import WilsonConcat

/-!
# A transported Fourier polynomial and the action of a left Wilson factor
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
def liftSymbol (A : Config n) (F : Torus → SpinMap) : LinkEnd n :=
  ∑' z, linkMap A z (mFourierCoeff F z)

def liftWilson (A : Config n) (b : Bool) : LinkEnd n :=
  ∑ s : Option Step, linkMap A (stepOf s) (hopping b s)

theorem lift_unit (A : Config n) : liftSymbol A (radialPower 0) = 1 := by
  have e : radialPower 0 = fun _ => (1:SpinMap) := by funext x;rw [radialPower,pow_zero]
  rw [e,liftSymbol,tsum_eq_single 0,spin_coeff_unit,if_pos rfl,link_zero]
  intro z hz
  rw [spin_coeff_unit,if_neg hz,map_zero]

include h in
theorem lift_series (A : Config n) :
    HasSum (fun z => linkMap A z (mFourierCoeff F z)) (liftSymbol A F) :=
  (summable_of_ne_finset_zero (s:=freqCube r) fun z e => by
    rw [freq_zero h z e,map_zero]).hasSum

include c h in
theorem lift_difference (A : Config n) {l : ℕ} (d : Continuous G) (p : withinRadius G l)
    (k : ℂ) :
    liftSymbol A (F - (fun x => k • G x)) = liftSymbol A F - k • liftSymbol A G := by
  have z := (lift_series h A).sub ((lift_series p A).const_smul k)
  rw [←z.tsum_eq,liftSymbol]
  apply tsum_congr
  intro i
  rw [spin_coeff_sub i c (continuous_const.smul d),spin_coeff_smul,map_sub,map_smul]

def hopSum (A : Config n) (b : Bool) (s : Option Step) (F : Torus → SpinMap) (z : Index) :=
  linkMap A z (hopping b s * mFourierCoeff F (z-stepOf s))

include h in
theorem hop_summable (A : Config n) (b : Bool) (s : Option Step) :
    Summable (hopSum A b s F) := by
  apply summable_of_ne_finset_zero (s:=(freqCube r).image (fun z => stepOf s+z))
  intro z e
  have j : z-stepOf s ∉ freqCube r :=
    fun g => e (mem_image.mpr ⟨_,g,add_sub_cancel _ _⟩)
  rw [hopSum,freq_zero h _ j,mul_zero,map_zero]

include h c in
theorem lift_left (A : Config n) (b : Bool) :
    liftSymbol A (fun x => fourierWilson b x * F x) =
      ∑ s : Option Step, ∑' z, linkMap A (stepOf s+z) (hopping b s * mFourierCoeff F z) := by
  have e : liftSymbol A (fun x => fourierWilson b x * F x) =
      ∑' z, ∑ s : Option Step, hopSum A b s F z := by
    unfold liftSymbol
    exact tsum_congr fun z => by rw [spin_coeff_wilson _ b c,map_sum]; rfl
  rw [e,Summable.tsum_finsetSum (fun s _ => hop_summable h A b s)]
  apply sum_congr rfl
  intro s _
  rw [←(Equiv.addLeft (stepOf s)).tsum_eq (hopSum A b s F)]
  apply tsum_congr
  intro z
  simp only [hopSum,Equiv.coe_addLeft,add_sub_cancel_left]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.lift_unit
#print axioms XuGap.MagneticGrid.lift_series
#print axioms XuGap.MagneticGrid.lift_difference
#print axioms XuGap.MagneticGrid.hop_summable
#print axioms XuGap.MagneticGrid.lift_left
