import WilsonMatrix
import FineForm

/-!
# Ordered site, spin and color entries of each periodic shift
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

def orientedShift (A : Config n) (s : Step) : Op n :=
  if s.2 then fineShift A 1 s.1 else star (fineShift A 1 s.1)

theorem shift_entry (A : Config n) (s : Step) (i j : Slot n) :
    orientedShift A s i j =
      if j.1 = neighbor i.1 s ∧ i.2.1 = j.2.1 then
        adMatrix (carry A i.1 s) i.2.2 j.2.2 else 0 := by
  rcases s with ⟨k,_|_⟩
  · have h : i.1 = advance j.1 k ↔ j.1 = retreat i.1 k := by
      constructor
      · intro e
        rw [e,forward_back]
      intro e
      rw [e,back_forward]
    simp only [orientedShift,Bool.false_eq_true,ite_false,Matrix.star_apply,fineShift,
      neighbor,carry,adjoint_inverse,Matrix.conjTranspose_apply,h,eq_comm (a:=j.2.1)]
    split
    · next e => rw [e.1]; simp [adMatrix]
    simp
  simp [orientedShift,fineShift,neighbor,carry,adMatrix]

theorem shift_field (A : Config n) (s : Step) (v : Fields n) (x : Site n) :
    onFields (orientedShift A s) v x = fiberAct (carry A x s) (v (neighbor x s)) := by
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro i
  change flatten n (onFields (orientedShift A s) v) (x,i,j) =
    (adMatrix (carry A x s) *ᵥ fun k => v (neighbor x s) k i) j
  rw [flatten_onFields]
  simp [mulVec,dotProduct,Slot,Fintype.sum_prod_type,shift_entry,ite_and]
  rfl

omit [NeZero n] in
theorem spin_field (i : Fin 4) (v : Fields n) (x : Site n) (j : Fin 3) :
    onFields (liftSpin (gammaSpin i)) v x j =
      asSite.symm ((gammaSpin i) *ᵥ asSite (v x j)) := by
  apply PiLp.ext
  intro k
  change flatten n (onFields (liftSpin (gammaSpin i)) v) (x,k,j) = _
  rw [flatten_onFields]
  simp [mulVec,dotProduct,Slot,Fintype.sum_prod_type,liftSpin,ite_and]
  rfl

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.shift_entry
#print axioms XuGap.MagneticGrid.shift_field
#print axioms XuGap.MagneticGrid.spin_field
