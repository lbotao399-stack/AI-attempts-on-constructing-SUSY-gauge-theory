import WilsonUnit

/-!
# Conjugation of the Euclidean operator norm to the reflected link fields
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

theorem read_onto (n : ℕ) [NeZero n] : Function.Surjective (readField n) := by
  have h : finrank ℂ (Fields n) = finrank ℂ (LinkFields n) := by
    unfold Fields LinkFields
    rw [grid_rank,grid_rank (ι:=FlatSite n),Fintype.card_congr (neutralSite n)]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=(readField n).toLinearMap) h).mp (readField n).injective

def toLink (n : ℕ) [NeZero n] := LinearIsometryEquiv.ofSurjective (readField n) (read_onto n)

def conjugateField (M : Op n) : LinkEnd n :=
  LinearMap.toContinuousLinearMap
    ((toLink n).toLinearEquiv.toLinearMap.comp
      ((onFields M).comp (toLink n).symm.toLinearEquiv.toLinearMap))

theorem conjugate_eval (M : Op n) (v : Fields n) :
    conjugateField M (readField n v) = readField n (onFields M v) := by
  change toLink n (onFields M ((toLink n).symm (toLink n v))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem link_ext (M N : LinkEnd n) (h : ∀ v, M (readField n v) = N (readField n v)) : M=N := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := read_onto n x
  exact h v

def readMatrix (n : ℕ) [NeZero n] : Op n →L[ℂ] LinkEnd n :=
  LinearMap.toContinuousLinearMap
    { toFun := conjugateField
      map_add' := by
        intro M N
        apply link_ext
        intro v
        rw [ContinuousLinearMap.add_apply,conjugate_eval,conjugate_eval,conjugate_eval,←map_add]
        apply congrArg (readField n)
        apply (flatten n).injective
        rw [map_add,flatten_onFields,flatten_onFields,flatten_onFields,add_mulVec]
      map_smul' := by
        intro c M
        apply link_ext
        intro v
        rw [RingHom.id_apply,ContinuousLinearMap.smul_apply,conjugate_eval,conjugate_eval,←map_smul]
        apply congrArg (readField n)
        apply (flatten n).injective
        rw [map_smul,flatten_onFields,flatten_onFields,smul_mulVec_assoc] }

theorem read_eval (M : Op n) (v : Fields n) :
    readMatrix n M (readField n v) = readField n (onFields M v) :=
  conjugate_eval M v

theorem read_one (n : ℕ) [NeZero n] : readMatrix n 1 = 1 := by
  apply link_ext
  intro v
  rw [read_eval,ContinuousLinearMap.one_apply]
  apply congrArg (readField n)
  apply (flatten n).injective
  rw [flatten_onFields,one_mulVec]

theorem read_mul (M N : Op n) :
    readMatrix n (M*N) = readMatrix n M * readMatrix n N := by
  apply link_ext
  intro v
  rw [ContinuousLinearMap.mul_apply,read_eval,read_eval,read_eval,onFields_mul]

theorem read_power (M : Op n) (j : ℕ) : readMatrix n (M^j) = readMatrix n M ^ j := by
  induction j with
  | zero => rw [pow_zero,pow_zero,read_one]
  | succ i ih => rw [pow_succ,pow_succ,read_mul,ih]

omit [NeZero n] in
theorem euclid_norm (v : Fields n) :
    ‖(EuclideanSpace.equiv (Slot n) ℂ).symm (flatten n v)‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,flatten_norm_sq]
  rfl

theorem read_norm (M : Op n) : ‖readMatrix n M‖ ≤ ‖M‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  obtain ⟨v,rfl⟩ := read_onto n x
  rw [read_eval,(readField n).norm_map,(readField n).norm_map,
    ←euclid_norm (onFields M v),flatten_onFields,←euclid_norm v]
  exact Matrix.l2_opNorm_mulVec M ((EuclideanSpace.equiv (Slot n) ℂ).symm (flatten n v))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.read_onto
#print axioms XuGap.MagneticGrid.conjugate_eval
#print axioms XuGap.MagneticGrid.link_ext
#print axioms XuGap.MagneticGrid.read_eval
#print axioms XuGap.MagneticGrid.read_one
#print axioms XuGap.MagneticGrid.read_mul
#print axioms XuGap.MagneticGrid.read_power
#print axioms XuGap.MagneticGrid.euclid_norm
#print axioms XuGap.MagneticGrid.read_norm
