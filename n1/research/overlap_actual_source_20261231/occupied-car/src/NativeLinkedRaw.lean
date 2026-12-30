import NativeLinkedWedge
import NativeTopOrientation
import XuGap.ActualU2PairWardTransfer

/-! Historical all-rank native occupied raw functional, attached to the
actual owner's already checked linked source, Ward matrix and paired
basis. The common top coefficient fixes the scale without a D inverse. -/
namespace Step17Source.Occupied.NativePair
noncomputable section
open scoped Matrix BigOperators
open Matrix XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU2ExteriorBerezin XuGap.ActualU2BerezinAnnihilation
open XuGap.ActualU2PairParticleHole XuGap.ActualU2PhysicalTopFunctional
open XuGap.ActualU2LinearParticleHole XuGap.ActualU2FieldExteriorRepresentation
open XuGap.ActualU2OccupiedWardOperators XuGap.ActualU2ExteriorCAR
open XuGap.ActualU2PairedTopRecursion XuGap.ActualU2OccupiedWedgeAnnihilation
open XuGap.ActualU2PairWardTransfer XuGap.ActualU2TopReferenceVacuum
open XuGap.ActualU2GaussianExpWard XuGap.ActualU2QuaternionicBasis
open Step17Source.Occupied.Native Step17Source.Occupied.Reindex
variable (N : ℕ+)

theorem pair_native_complement (P:Op N.val) (v:PVec (pairCount N.val)):
    pairNative P v+pairNative (1-P) v=v := by
  rw [pairNative_sub,pairNative_one,LinearMap.sub_apply,LinearMap.id_apply]
  abel

theorem native_pair_y_field (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0)
    (L:List (Euc N×Euc N)) (hL:GoodPairs (antiunitary N) (occupiedRange N U) L):
    ∀ v,yDual (nativePlus N.val) (dualOf v) (pairWedge (pairedColumns N L))=
      fieldLinear (nativePlus N.val) (pairNative (charge*overlap (linkedConfig N U)) v) (pairWedge (pairedColumns N L)) := by
  let P:=occupiedLinked N U
  let Q:Op N.val:=1-P
  let A:Op N.val:=charge*overlap (linkedConfig N U)
  have hm1:P.map star*A=P.map star*((-J N)*chirPlus N) := by
    calc
      _ = -J N*P*chirPlus N := (actual_A_projection_identities N β hc U hw).1
      _ = P.map star*((-J N)*chirPlus N) := by
        simp only [neg_mul,mul_neg,←mul_assoc]
        rw [occupied_bar_intertwine N β hc U hw]
  have hm2:Q*((-J N)*A)=Q*chirMinus N := by
    rw [←mul_assoc,mul_neg,←neg_mul]
    exact (actual_A_projection_identities N β hc U hw).2
  have h1:∀ v,pairNative (P.map star) (pairNative A v)=
      pairNative (P.map star) (-(pairJ (plusProjection (nativePlus N.val) v))) := by
    intro v
    have hh:=congrArg (fun M:Op N.val=>pairNative M v) hm1
    simpa only [pairNative_mul,LinearMap.comp_apply,pairNative_neg,LinearMap.neg_apply,pairNative_J,pairNative_plus] using hh
  have h2:∀v,pairNative Q (-(pairJ (pairNative A v)))=pairNative Q (minusProjection (nativePlus N.val) v) := by
    intro v
    have hh:=congrArg (fun M:Op N.val=>pairNative M v) hm2
    simpa only [pairNative_mul,LinearMap.comp_apply,pairNative_neg,LinearMap.neg_apply,pairNative_J,pairNative_minus] using hh
  have hQ: (Q.map star)=1-P.map star := by
    unfold Q
    ext i j
    simp [Matrix.map_apply,Matrix.sub_apply,Matrix.one_apply]
  apply occupied_y_field (nativePlus N.val) (pairNative P) (pairNative (P.map star)) (pairNative Q) (pairNative (Q.map star))
  · exact pair_native_creation N U L hL
  · exact pair_native_annihilation N U ((Paper.wilsonFamily N β hc).regular U hw) L hL
  · exact pair_native_complement N P
  · intro v
    rw [hQ]
    exact pair_native_complement N _ v
  · exact h1
  · exact h2

def nativeFlatOrder : Fin (pairCount N.val*2) ≃ Slot N.val :=
  (finProdFinEquiv (m:=pairCount N.val) (n:=2)).symm.trans (pairToSlot N.val)

def nativeFlatMatrix (A:Op N.val):Matrix (Fin (pairCount N.val*2)) (Fin (pairCount N.val*2)) ℂ :=
  Matrix.reindex (nativeFlatOrder N).symm (nativeFlatOrder N).symm A

theorem nativeFlatMatrix_skew (A:Op N.val) (h:Aᵀ= -A):
    (nativeFlatMatrix N A)ᵀ= -nativeFlatMatrix N A := by
  ext i j
  change A (nativeFlatOrder N j) (nativeFlatOrder N i)= -A (nativeFlatOrder N i) (nativeFlatOrder N j)
  exact congrArg (fun B:Op N.val=>B (nativeFlatOrder N i) (nativeFlatOrder N j)) h

theorem native_flat_to_pair (A:Op N.val) (v:Fin (pairCount N.val*2)→ℂ):
    flattenToPair (pairCount N.val) (nativeFlatMatrix N A *ᵥ v)=pairNative A (flattenToPair (pairCount N.val) v) := by
  funext i
  rw [pairNative_apply]
  change (∑ j:Fin (pairCount N.val*2),nativeFlatMatrix N A (finProdFinEquiv i) j*v j)=
    ∑ j:PairSlot (pairCount N.val),A (pairToSlot N.val i) (pairToSlot N.val j)*v (finProdFinEquiv j)
  apply (Fintype.sum_equiv (finProdFinEquiv (m:=pairCount N.val) (n:=2)) _ _ ?_).symm
  intro j
  change A (pairToSlot N.val i) (pairToSlot N.val j)*v (finProdFinEquiv j)=
    A (nativeFlatOrder N (finProdFinEquiv i)) (nativeFlatOrder N (finProdFinEquiv j))*v (finProdFinEquiv j)
  simp [nativeFlatOrder]

theorem actual_linked_skew (U : Paper.GaugeField (N*2)) (h : Paper.Regular (Paper.fermionLinks U)) :
    ((charge:Op N.val)*overlap (linkedConfig N U))ᵀ =
      -((charge:Op N.val)*overlap (linkedConfig N U)) := by
  have he : (charge:Op N.val)*overlap (linkedConfig N U) =
      majoranaMatrix (linkedConfig N U) masslessTuning := by rw [majoranaMatrix,massive_zero]
  rw [he]
  apply (reindexOp N (targetCut N)).injective
  rw [reindex_transpose,map_neg,linked_kernel_equal N U h]
  rw [Step17Source.Bilinear.originalKernel_eq,Matrix.transpose_neg,Matrix.transpose_mul,
    Paper.spin_transpose,Paper.charge_skew,Paper.spin_neg,mul_neg,neg_neg,neg_neg]
  exact Paper.overlap_transpose _ _ h

def nativeGeometry (h : Even N.val) : Geometry where
  n := N.val
  lower := by have hn := N.pos; obtain ⟨a,ha⟩:=h; omega
  even := h

/-- Actual paired-order occupied raw functional equals the literal Gaussian
functional, with EXACT unit top coefficient. Applies at every occupied rank
on nonzero owner fine support and even physical side. -/
theorem actual_raw_occupied_equals_gaussian (hEven : Even N.val)
    (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0)
    (L:List (Euc N×Euc N)) (hL:GoodPairs (antiunitary N) (occupiedRange N U) L) :
    rawFunctionalFlat (nativePlus N.val) (pairedPlusEquiv (nativePlus N.val) (nativePlusEquiv N.val))
      (pairWedge (pairedColumns N L)) =
      XuGap.ActualU2GaussianIntegralRead.gaussianIntegralAt
        (nativeFlatMatrix N (charge*overlap (linkedConfig N U))) (pairCount N.val) := by
  refine occupied_raw_equals_gaussian_flat _ _ _ _ ?_ (pairNative (charge*overlap (linkedConfig N U))) ?_ ?_ ?_
  · exact nativeFlatMatrix_skew N _ (actual_linked_skew N U ((Paper.wilsonFamily N β hc).regular U hw))
  · exact native_flat_to_pair N _
  · exact native_pair_y_field N β hc U hw L hL
  · rw [native_pair_top_recursion N U L hL]
    exact native_reference_top_vacuum (nativeGeometry N hEven)

end
end Step17Source.Occupied.NativePair
#print axioms Step17Source.Occupied.NativePair.native_pair_y_field
#print axioms Step17Source.Occupied.NativePair.native_flat_to_pair
#print axioms Step17Source.Occupied.NativePair.actual_linked_skew
#print axioms Step17Source.Occupied.NativePair.actual_raw_occupied_equals_gaussian
