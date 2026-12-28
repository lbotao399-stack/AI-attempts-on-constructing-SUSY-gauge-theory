import WilsonAction

/-!
# The actual fine occupied space supplies the comparison without a graph input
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
open scoped Matrix.L2OpNorm
open Module
open XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame (H H0 inc lap diff)
open XuGap.ActualU1PolarityConvergenceU01 (polarity_series_summable)
variable {β : ℝ}
open XuGap.OriginalMeasure.Occupied (posChir negChir pos_quat)
open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {D : ℝ}
open XuGap.ActualNativeQuaternionicMatrix
open XuGap.ActualMagneticGraphInverse (geomTail)

theorem fine_nonneg : 0 ≤ fineCost :=
  add_nonneg (mul_nonneg (by norm_num) series_nonneg) (mul_nonneg (by norm_num) moment_nonneg)

omit [NeZero n] in
theorem total_row (M : Op n) :
    rowBound (fun _ _ => 1) M (∑ i, ∑ j, ‖M i j‖) := by
  intro i
  simp only [one_mul]
  exact single_le_sum (f:=fun l => ∑ j, ‖M l j‖)
    (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ i)

theorem fine_transport (A : Config n) (v : Fields n) :
    onFields (fineOccupied (seam A) 1) (gridJ physicalJ v) =
    gridJ physicalJ (onFields (fineOccupied (seam A) 1) v) :=
  commutes_on_fields (real_scaled (jReal_add _ _ _ (jReal_one _)
    (real_polar (kernel_real (seam A) 1))) _ (by norm_num)) v

def fineBand (h : twistedGauge β A ≠ 0) (a : 0 ≤ D) (t : loops (seam A) (D*(n:ℝ)⁻¹^2)) :
    Band A (fineCost * D) where
  H := fineOccupied (seam A) 1
  C₀ := 0
  w := fun _ _ => 1
  hw := fun _ _ => le_rfl
  hd := fun _ => rfl
  ht := fun _ _ _ => (one_mul _).symm.le
  hs := fun _ _ => rfl
  hh := (fine_projection h).sq
  hH := (fine_projection h).adjoint
  hc := mul_zero _
  ch := zero_mul _
  A := ∑ i, ∑ j, ‖fineOccupied (seam A) 1 i j‖
  b := 0
  ha := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  hb := le_rfl
  hb' := zero_lt_one
  hHr := total_row _
  hHc := hermitian_col _ (fun _ _ => rfl) _ (fine_projection h).adjoint _ (total_row _)
  hCr := by intro i; simp
  hCc := by intro j; simp
  small := by
    have := fine_nonneg
    simp only [mul_zero,zero_mul,zero_div,zero_add,add_zero]
    positivity
  transport := by rw [add_zero]; exact fine_transport A
  width := 0
  comparison := by
    intro u
    simpa only [←mul_assoc] using fine_comparison h (by positivity) t u

omit [NeZero n] in
theorem empty_graph (M : Op n) (s : Mᴴ=M) (e : M*M=M) : graphF M 0 = M := by
  have f : geomTail (0:Op n) = 0 := by ext i j; simp [geomTail]
  rw [graphF,add_zero,mul_zero,f,add_zero,mul_one,s,e]

theorem fine_graph (h : twistedGauge β A ≠ 0) (a : 0 ≤ D) (t : loops (seam A) (D*(n:ℝ)⁻¹^2)) :
    (fineBand h a t).F = fineOccupied (seam A) 1 :=
  empty_graph _ (fine_projection h).adjoint (fine_projection h).sq

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.fine_nonneg
#print axioms XuGap.MagneticGrid.total_row
#print axioms XuGap.MagneticGrid.fine_transport
#print axioms XuGap.MagneticGrid.empty_graph
#print axioms XuGap.MagneticGrid.fine_graph
