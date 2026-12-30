import OriginalActualNativeBandProjection948
import OriginalActualNativeReversePath948
import OriginalActualBandHermitian948

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open scoped Matrix BigOperators
namespace XuGap.OriginalActualNativeFreeBandSource948
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualNativeSignedRootedPredictor851
open ActualNativeSignedPathStokes948 ActualNativePathEdit948 ActualNativeNonabelianPathStokes948
open OriginalActualCompletePathMatrix948 OriginalActualCovariantFreeDefect948
noncomputable section
local instance : NormedAddCommGroup Mat2 := Matrix.frobeniusNormedAddCommGroup
variable {n : ℕ} [NeZero n] {k : Type}

/-- Actual original reversed complete path list. This is an occurrence
bijection, not equality of a previously summed numerical endpoint
matrix. The actual AP sign is in the coefficient and the reverse
native step reads its original positive predecessor. -/
structure NativeReversal (A : NativeFreePaths n k) where
  rev : ∀ i j, A.W.Path i j ≃ A.W.Path j i
  path_eq : ∀ i j p, A.path j i (rev i j p)=reversePath (A.path i j p)
  coef_eq : ∀ i j p, A.W.coef j i (rev i j p)=star (A.W.coef i j p)

theorem nativeTransport_reverse (A : NativeFreePaths n k) (r : NativeReversal A)
    (U : Config n) (i j : k) (p : A.W.Path i j) :
    (nativeCovariant A U).transport j i (r.rev i j p)=
      ((nativeCovariant A U).transport i j p)⁻¹ := by
  simp only [nativeCovariant,r.path_eq]
  rw [← A.endpoint i j p]
  exact reverse_transport _ _ _

/-- Actual native reversed coefficient source gives Hermiticity before
the Band correction. The reverse matching is genuine physical path
data; numerical Hermiticity alone would not license an arbitrary
inconsistent covariantization. -/
theorem dressed_native_star (A : NativeFreePaths n k) (r : NativeReversal A) (U : Config n) :
    star (signed (dressed (nativeCovariant A U)))=signed (dressed (nativeCovariant A U)) := by
  ext i j
  change star (signed (dressed (nativeCovariant A U)) j i) =
    signed (dressed (nativeCovariant A U)) i j
  letI := A.W.finite i.1 j.1
  letI := A.W.finite j.1 i.1
  simp only [signed,dressed,nativeCovariant]
  rw [← Equiv.sum_comp (r.rev i.1 j.1)]
  simp only [star_sum,star_mul,r.coef_eq,star_star]
  apply Finset.sum_congr rfl
  intro p _
  have h := nativeTransport_reverse A r U i.1 j.1 p
  simp only [nativeCovariant] at h
  rw [h,adjoint_inverse]
  simp [mul_comm]

variable [Fintype k] [DecidableEq k] [Nonempty k]
local instance : NormedRing (Matrix (k × Fin 3) (k × Fin 3) ℂ) := Matrix.linftyOpNormedRing
local instance : NormedAlgebra ℂ (Matrix (k × Fin 3) (k × Fin 3) ℂ) := Matrix.linftyOpNormedAlgebra

/-- The actual generated unmasked native projection is Hermitian in
addition to the exact idempotence, given the true original reversed
path prescription and actual countable physical moment bounds. -/
theorem nativeProjection_star (A : NativeFreePaths n k) (r : NativeReversal A)
    (Q : k→k→List Step) (U : Config n)
    (δ b : ℝ) (hδ : 0≤δ) (hb : 0≤b) (hsmall : 6*b<1)
    (hweak : ∀ x i j, ‖plaquette U x i j-1‖≤δ)
    (hrow : ∀ i, ∑ j, nativeMoment (pairNative A) Q δ i j≤b)
    (hcol : ∀ j, ∑ i, nativeMoment (pairNative A) Q δ i j≤b)
    (hw : WeightsGEOne A.W) (hflat : signed A.W*signed A.W=1)
    (hQ : ∀ i,Q i i=[]) :
    star (nativeProjection A Q U)=nativeProjection A Q U := by
  have hBoth := nativeDefect_both A Q U δ b hδ hweak hrow hcol
  have he : ‖signed (nativeDefect A Q U)‖ < 1 :=
    (norm_signed_le_pathRow _ (6*b) (by positivity) (nativeDefect_weights A Q U hw) hBoth.1).trans_lt hsmall
  have hID := nativeDefect_signed A Q U hflat hQ
  rw [hID] at he
  unfold nativeProjection nativeSign
  rw [hID]
  exact bandProjection_star _ (dressed_native_star A r U) he

end
end XuGap.OriginalActualNativeFreeBandSource948
#print axioms XuGap.OriginalActualNativeFreeBandSource948.nativeTransport_reverse
#print axioms XuGap.OriginalActualNativeFreeBandSource948.dressed_native_star
#print axioms XuGap.OriginalActualNativeFreeBandSource948.nativeProjection_star
