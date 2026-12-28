import WilsonFubini

/-!
# All twenty-four axis orders give the same one-link operator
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
open XuGap.ActualNativeAxisOrder (orderWord orderWord_displacement orderWord_length AxisOrder)
open XuGap.ActualNativeFinitePath (gridPath)
open XuGap.ActualNativeOrderAverage (avgOrders_const)
open XuGap.ActualFiniteSU2OverlapU01 (advance adjColor chir gammaSpin liftSpin slack polarity)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_inverse)
open Matrix

theorem step_unique : Function.Injective stepVector := by
  rintro ⟨i,d⟩ ⟨j,e⟩ a
  have r := congrFun a i
  by_cases b : i=j
  · subst j
    cases d <;> cases e <;> simp_all [stepVector]
  cases d <;> simp [stepVector,b] at r

theorem step_one (s : Step) : indexLength (stepVector s) = 1 := by
  rcases s with ⟨i,_|_⟩ <;> simp [indexLength,stepVector,apply_ite]

theorem ordered_one (s : Step) (σ : AxisOrder) : orderWord (stepVector s) σ = [s] := by
  have e := (orderWord_length (stepVector s) σ).trans (step_one s)
  obtain ⟨t,r⟩ := List.length_eq_one_iff.mp (show (orderWord (stepVector s) σ).length = 1 by
    exact_mod_cast e)
  have m := orderWord_displacement (stepVector s) σ
  rw [r] at m ⊢
  simp only [XuGap.ActualMagneticPathTransport.displacement,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero] at m
  rw [step_unique m]

theorem order_one (A : Config n) (x : FlatSite n) (s : Step) :
    orderTransport n (nativeStep A) x (stepVector s) = nativeStep A x s := by
  simp only [orderTransport,ordered_one,gridPath,mul_one,avgOrders_const]

theorem link_one (A : Config n) (x : Site n) (s : Step) (v : Fields n) (T : SpinMap) :
    linkMap A (stepVector (turnStep s)) T (readField n v) (neutralSite n x) =
    spinLift T (readFiber (fiberAct (carry A x s) (v (neighbor x s)))) := by
  rw [link_eval,order_one,shift_neighbor,readField_at,nativeStep_at,readFiber_link]

theorem link_onsite (A : Config n) (b : Bool) :
    linkMap A (stepOf none) (hopping b none) = (3:ℂ) • (1:LinkEnd n) := by
  rw [stepOf,hopping,map_smul,link_zero]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.step_unique
#print axioms XuGap.MagneticGrid.step_one
#print axioms XuGap.MagneticGrid.ordered_one
#print axioms XuGap.MagneticGrid.order_one
#print axioms XuGap.MagneticGrid.link_one
#print axioms XuGap.MagneticGrid.link_onsite
