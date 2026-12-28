import NativeGrade
import XuGap.ActualNativeHalfOverlapEnergy

/-!
# The unsquared spectral sign at the actual reflected links
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 4000

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Site Slot)
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeSpectralProjection
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeTorusWeight (torusShift torusWeight torusWeight_ge)
open XuGap.ActualNativeQColor (COp)
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativePhysicalSignSize
variable {n : ℕ} [NeZero n] {δ : ℝ} {A : Config n}
open XuGap.ActualNativeOrderedTransport
open XuGap.ActualNativePhysicalSignWeightedDefect

def loss (δ : ℝ) : ℝ := 96*δ*nativeMoment 2*nativeMoment 0

theorem loss_nonneg (d : 0 ≤ δ) : 0 ≤ loss δ := by
  have a := nativeMoment_nonneg 0
  have b := nativeMoment_nonneg 2
  unfold loss
  positivity

open XuGap.ActualMagneticSignedPaths (Step stepVector opposite)
open XuGap.ActualNativeFinitePath (gridPath)
open XuGap.ActualNativeBandSignHaar (HIndex)

def productDistance {E : Type*} [NormedRing E] (a b c : E) := ‖a*b-c‖

omit [NeZero n] in
theorem order_distance {E : Type*} [NormedRing E] [NormOneClass E] [NormedAlgebra ℂ E]
    (U : ActualNativeTorusWeight.Site n → Step → E)
    (d : 0 ≤ δ) (p : ∀ x a, ‖U x a‖ ≤ 1)
    (b : ∀ x a, U x a * U (torusShift n x (stepVector a)) (opposite a) = 1)
    (l : ∀ x a b, ‖gridPath n U x [a,b,opposite a,opposite b] - 1‖ ≤ δ)
    (x : ActualNativeTorusWeight.Site n) (r s : Index) :
    productDistance (orderTransport n U x r) (orderTransport n U (torusShift n x r) s)
      (orderTransport n U x (r+s)) ≤ (2*δ)*(indexLength r + indexLength s)^2 :=
  orderTransport_concat n U p δ d b l x r s

theorem product_distance_op (a b c : COp) : productDistance a b c = ‖a*b-c‖ := rfl

theorem native_concat (d : 0 ≤ δ) (h : loops A δ) (x : ActualNativeTorusWeight.Site n)
    (r s : HIndex) :
    ‖physicalOrderTransport n (nativeU A) x r *
      physicalOrderTransport n (nativeU A) (torusShift n x r) s -
      physicalOrderTransport n (nativeU A) x (r+s)‖ ≤
      (2*δ)*(indexLength r + indexLength s)^2 := by
  have e (y z) : physicalOrderTransport n (nativeU A) y z = orderTransport n (nativeStep A) y z :=
    rfl
  rw [←product_distance_op]
  simp only [e]
  unfold loops around at h
  exact order_distance (nativeStep A) d (native_norm A) (native_cancel A) h x r s

def signSource (k : ℕ) (A : Config n) := actualSignMatrix n k (nativeU A)

theorem sign_hermitian (k : ℕ) (A : Config n) : (signSource k A).IsHermitian :=
  actualSignMatrix_hermitian n k (nativeU A) (native_norm A) (native_star A)

def actualT (k : ℕ) (A : Config n) := spectralSign (signSource k A) (sign_hermitian k A)
def occupiedNative (k : ℕ) (A : Config n) :=
  1 - positiveProjection (signSource k A) (sign_hermitian k A)
def sampledH (k : ℕ) (A : Config n) : Op n := pullMatrix (occupiedNative k A)

theorem source_defect (d : 0 ≤ δ) (h : loops A δ) (k : ℕ) (i : FullIndex n) :
    ∑ j, ‖(signSource k A * signSource k A - 1) i j‖ ≤ loss δ := by
  let B := physicalSignKernel n k (nativeU A)
  let E (x y : FlatSite n) : COp :=
    (∑ z, B x z * B z y) - (if x=y then 1 else 0)
  have e : XuGap.ActualNativePhysicalSignMatrix.flatten E = signSource k A * signSource k A - 1 := by
    unfold E B signSource actualSignMatrix
    rw [flatten_sub,flatten_mul,flatten_one]
  have f := physicalSignKernel_defect_fromConcat n k (nativeU A) δ d (native_norm A)
    (native_concat d h)
  have r := flatten_row E _ f.1 i
  rw [e] at r
  refine (Finset.sum_le_sum fun j _ => le_mul_of_one_le_left (norm_nonneg _)
    (show 1 ≤ fullWeight n i j from torusWeight_ge n nativeRate nativeRate_nonneg i.1 j.1)).trans ?_
  exact r.trans_eq (by unfold loss; ring)

theorem native_idem (d : 0 ≤ δ) (h : loops A δ) (q : loss δ < 1) (k : ℕ) :
    occupiedNative k A * occupiedNative k A = occupiedNative k A := by
  have e := positiveProjection_idem _ (sign_hermitian k A) (loss δ) q (source_defect d h k)
  unfold occupiedNative
  rw [sub_mul,one_mul,mul_sub,mul_one,e,sub_self,sub_zero]

theorem native_self (k : ℕ) (A : Config n) : (occupiedNative k A)ᴴ = occupiedNative k A := by
  have e : (positiveProjection _ (sign_hermitian k A))ᴴ = positiveProjection _ (sign_hermitian k A) :=
    positiveProjection_star _ _
  rw [occupiedNative,conjTranspose_sub,conjTranspose_one,e]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.loss_nonneg
#print axioms XuGap.MagneticGrid.order_distance
#print axioms XuGap.MagneticGrid.product_distance_op
#print axioms XuGap.MagneticGrid.native_concat
#print axioms XuGap.MagneticGrid.sign_hermitian
#print axioms XuGap.MagneticGrid.source_defect
#print axioms XuGap.MagneticGrid.native_idem
#print axioms XuGap.MagneticGrid.native_self
