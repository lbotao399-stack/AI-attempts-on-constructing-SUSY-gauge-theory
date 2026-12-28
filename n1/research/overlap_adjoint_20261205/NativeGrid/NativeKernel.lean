import NativeAverage
import XuGap.ActualNativeHalfOverlapComparator

/-!
# All lifts of each endpoint enter the actual half-overlap comparator
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 advance fundamental)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite stepVector_opposite opposite_opposite)
open XuGap.ActualNativeTorusWeight (torusShift torusShift_add torusShift_zero)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_one adjoint_mul)
open XuGap.ActualNativeSpinColorLift
variable {n : ℕ} [NeZero n]
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualNativeFinitePath
open XuGap.ActualNativeOrderedTransport
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeBandKernel (KOp)
open XuGap.ActualMagneticPathTransport (displacement)
open Matrix
open XuGap.ActualNativeQColor (COp SC)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativePhysicalSignMatrix (FullIndex actualSignMatrix actualSignMatrix_hermitian)
open XuGap.ActualNativePhysicalSignComparator
open XuGap.ActualNativeHalfOverlapComparator
open XuGap.ActualNativeColorMatrix
open XuGap.ActualMagneticTransportedConvolution

def nativeArray (v : Grid (FlatSite n) Fiber) (i : FullIndex n) : ℂ :=
  v i.1 i.2.1 i.2.2

theorem array_energy (v : Grid (FlatSite n) Fiber) :
    ∑ i, ‖nativeArray v i‖^2 = ‖v‖^2 := by
  rw [Fintype.sum_prod_type,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro j _
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

theorem array_sub (v w : Grid (FlatSite n) Fiber) :
    nativeArray (v-w) = nativeArray v - nativeArray w := rfl

theorem color_contract (B : COp) (v : Fiber) (i : CIndex) :
    ∑ j : CIndex, colorEntry B i j * v j.1 j.2 = ⟪colorBasis i,B v⟫_ℂ := by
  conv_rhs => rw [←colorBasis_expansion v,map_sum,inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,inner_smul_right,colorEntry,mul_comm]

theorem native_contract (B : FlatSite n → FlatSite n → COp)
    (v : Grid (FlatSite n) Fiber) (i : FullIndex n) :
    (XuGap.ActualNativePhysicalSignMatrix.flatten B *ᵥ nativeArray v) i =
      (∑ y, B i.1 y (v y) : Fiber) i.2.1 i.2.2 := by
  rw [mulVec,dotProduct,Fintype.sum_prod_type,←colorBasis_inner i.2 (∑ y, B i.1 y (v y)),inner_sum]
  simp only [XuGap.ActualNativePhysicalSignMatrix.flatten,nativeArray]
  apply Finset.sum_congr rfl
  intro y _
  exact color_contract (B i.1 y) (v y) i.2

theorem lifted_kernel (k : ℕ) (A : Config n) (v : Fields n) (x : FlatSite n) :
    HasSum (fun z => meanOffset k A v z x)
      (∑ y, physicalBandKernel n k (nativeU A) x y (readField n v y)) := by
  let T := physicalOrderTransport n (nativeU A)
  let f (y : FlatSite n) (z : Index) :=
    if torusShift n x z = y then nativeKColor k z * T x z else 0
  have h (y : FlatSite n) : Summable (f y) := Summable.of_norm
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (transportedKernel_term_norm (torusShift n) T (nativeKColor k)
        (physicalOrderTransport_norm n _ (native_norm A)) x y) (nativeKColor_summable k))
  have s (y : FlatSite n) : HasSum (fun z => f y z (readField n v y))
      (physicalBandKernel n k (nativeU A) x y (readField n v y)) :=
    (ContinuousLinearMap.apply ℂ Fiber (readField n v y)).hasSum (h y).hasSum
  have t := hasSum_sum (s := Finset.univ) (fun y _ => s y)
  have e (z : Index) : (∑ y, f y z (readField n v y)) = meanOffset k A v z x := by
    rw [Finset.sum_eq_single (torusShift n x z)]
    · dsimp only [f]
      rw [if_pos rfl,ContinuousLinearMap.mul_apply,nativeKColor,mean_value]
      have a : T x z = orderTransport n (nativeStep A) x z := rfl
      rw [a]
    · intro y _ ne
      dsimp only [f]
      rw [if_neg ne.symm,ContinuousLinearMap.zero_apply]
    · simp
  simpa only [e] using t

theorem averaged_matrix (k : ℕ) (A : Config n) (v : Fields n) :
    bandMatrix n k (nativeU A) *ᵥ nativeArray (readField n v) =
      nativeArray (∑' z, meanOffset k A v z) := by
  funext i
  rw [bandMatrix,native_contract]
  have a := (PiLp.proj (𝕜:=ℂ) 2 (fun _ : FlatSite n => Fiber) i.1).hasSum
    (mean_series k A v).hasSum
  have e : (∑ y, physicalBandKernel n k (nativeU A) i.1 y (readField n v y)) =
      (∑' z, meanOffset k A v z) i.1 := (lifted_kernel k A v i.1).unique a
  rw [e,nativeArray]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.array_energy
#print axioms XuGap.MagneticGrid.array_sub
#print axioms XuGap.MagneticGrid.color_contract
#print axioms XuGap.MagneticGrid.native_contract
#print axioms XuGap.MagneticGrid.lifted_kernel
#print axioms XuGap.MagneticGrid.averaged_matrix
