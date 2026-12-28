import XuGap.ActualU2NativeOccupiedWard
import XuGap.ActualU2AdmittedSkew
set_option linter.unusedSectionVars false
namespace XuGap.ActualU2NativeRawOccupiedIdentity
noncomputable section
open scoped Matrix BigOperators
open ActualFiniteSU2OverlapU01 ActualU2ChargeOrientation ActualU2NativeParticleHole ActualU2AdmittedSkew
open ActualU2PairedTopRecursion ActualU2PairParticleHole ActualU2PhysicalTopFunctional ActualU2NativeTopOrientation ActualU2TopReferenceVacuum
open ActualU2NativeQuaternionicBasis ActualU2QuaternionicBasis ActualU2NativeOccupiedWedge ActualU2NativeOccupiedWard
open ActualU2NativeOccupiedTransport ActualU2PairWardTransfer ActualU2GaussianIntegralRead ActualU2ExteriorBerezin
variable {n:ℕ} [NeZero n]
def nativeFlatOrder (n:ℕ):Fin (pairCount n*2)≃Slot n :=
  (finProdFinEquiv (m:=pairCount n) (n:=2)).symm.trans (pairToSlot n)
def nativeFlatMatrix (A:Op n):Matrix (Fin (pairCount n*2)) (Fin (pairCount n*2)) ℂ :=
  Matrix.reindex (nativeFlatOrder n).symm (nativeFlatOrder n).symm A
theorem nativeFlatMatrix_skew (A:Op n) (h:Aᵀ= -A):
    (nativeFlatMatrix A)ᵀ= -nativeFlatMatrix A := by
  ext i j
  change A (nativeFlatOrder n j) (nativeFlatOrder n i)= -A (nativeFlatOrder n i) (nativeFlatOrder n j)
  exact congrArg (fun B:Op n=>B (nativeFlatOrder n i) (nativeFlatOrder n j)) h
theorem native_flat_to_pair (A:Op n) (v:Fin (pairCount n*2)→ℂ):
    flattenToPair (pairCount n) (nativeFlatMatrix A *ᵥ v)=pairNative A (flattenToPair (pairCount n) v) := by
  funext i
  rw [pairNative_apply]
  change (∑ j:Fin (pairCount n*2),nativeFlatMatrix A (finProdFinEquiv i) j*v j)=
    ∑ j:PairSlot (pairCount n),A (pairToSlot n i) (pairToSlot n j)*v (finProdFinEquiv j)
  apply (Fintype.sum_equiv (finProdFinEquiv (m:=pairCount n) (n:=2)) _ _ ?_).symm
  intro j
  change A (pairToSlot n i) (pairToSlot n j)*v (finProdFinEquiv j)=
    A (nativeFlatOrder n (finProdFinEquiv i)) (nativeFlatOrder n (finProdFinEquiv j))*v (finProdFinEquiv j)
  simp [nativeFlatOrder]
theorem native_raw_occupied_equals_gaussian (g:Geometry) [NeZero g.n] (β:ℝ) (U:Config g.n)
    (h:gaugeDensity β U≠0) (L:List (Euc g.n×Euc g.n)) (hL:GoodPairs nativeAntiunitary (occupiedRange U) L):
    rawFunctionalFlat (nativePlus g.n) (pairedPlusEquiv (nativePlus g.n) (nativePlusEquiv g.n))
      (pairWedge (pairedColumns L))=gaussianIntegralAt (nativeFlatMatrix (charge*overlap U)) (pairCount g.n) := by
  refine occupied_raw_equals_gaussian_flat _ _ _ _ ?_ (pairNative (charge*overlap U)) ?_ ?_ ?_
  · apply nativeFlatMatrix_skew
    have hh:=actual_majorana_skew β U h 0
    simpa [majoranaMatrix,massive] using hh
  · exact native_flat_to_pair _
  · exact native_pair_y_field β U h L hL
  · rw [native_pair_top_recursion U L hL,native_reference_top_vacuum g]
#print axioms nativeFlatMatrix_skew
#print axioms native_flat_to_pair
#print axioms native_raw_occupied_equals_gaussian
end
end XuGap.ActualU2NativeRawOccupiedIdentity
