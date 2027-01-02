import ActualOldNativeFixedCountableShape432
import ActualOldNativeColorPathAddScalePrice432
namespace Step17Source.Occupied.Marked
open ActualOldNativeFixedCountableShape432
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
variable {I J K Read:Type}

def actualOldNativeMatchedColorPath432 {A B:ActualCountableColorPath I J Read}
    (h:ActualOldNativeFixedCountableShape432 A B):ActualCountableColorPath I J Read where
  Path:=A.Path
  coeff i j p:=B.coeff i j (h.shape i j p)
  lift:=A.lift
  reads:=A.reads
  weight:=A.weight
  weight_nonneg:=A.weight_nonneg

def actualOldNativeMatchedDeltaPath432 {A B:ActualCountableColorPath I J Read}
    (h:ActualOldNativeFixedCountableShape432 A B):ActualCountableColorPath I J Read where
  Path:=A.Path
  coeff i j p:=A.coeff i j p-B.coeff i j (h.shape i j p)
  lift:=A.lift
  reads:=A.reads
  weight:=A.weight
  weight_nonneg:=A.weight_nonneg

theorem actualOldNativeMatchedEntryPrice432 {A B:ActualCountableColorPath I J Read}
    (h:ActualOldNativeFixedCountableShape432 A B)(i:I)(j:J)(c d:Fin 3):
    actualOldNativeColorPathEntryPrice432 (actualOldNativeMatchedColorPath432 h) i j c d=
      actualOldNativeColorPathEntryPrice432 B i j c d:=by
  unfold actualOldNativeColorPathEntryPrice432
  change (∑'p:A.Path i j,ENNReal.ofReal (A.weight i j p*‖B.coeff i j (h.shape i j p) c d‖))=_
  simp_rw [h.sameWeight]
  exact (h.shape i j).tsum_eq (fun p=>ENNReal.ofReal (B.weight i j p*‖B.coeff i j p c d‖))

theorem actualOldNativeMatchedRowPrice432 {A B:ActualCountableColorPath I J Read}
    (h:ActualOldNativeFixedCountableShape432 A B)(i:I×Fin 3):
    actualOldNativeColorPathRowPrice432 (actualOldNativeMatchedColorPath432 h) i=
      actualOldNativeColorPathRowPrice432 B i:=by
  unfold actualOldNativeColorPathRowPrice432 actualOldNativeColorPathMatrixPrice432
  simp_rw [actualOldNativeMatchedEntryPrice432 h]
theorem actualOldNativeMatchedColPrice432 {A B:ActualCountableColorPath I J Read}
    (h:ActualOldNativeFixedCountableShape432 A B)(j:J×Fin 3):
    actualOldNativeColorPathColPrice432 (actualOldNativeMatchedColorPath432 h) j=
      actualOldNativeColorPathColPrice432 B j:=by
  unfold actualOldNativeColorPathColPrice432 actualOldNativeColorPathMatrixPrice432
  simp_rw [actualOldNativeMatchedEntryPrice432 h]

theorem actualOldNativeMatchedDeltaProductLeaf432
    {A A':ActualCountableColorPath I J Read}{B B':ActualCountableColorPath J K Read}
    (hA:ActualOldNativeFixedCountableShape432 A A')(hB:ActualOldNativeFixedCountableShape432 B B')
    (i:I)(j:J)(k:K)(p:A.Path i j)(q:B.Path j k):
    (actualOldNativeMatchedDeltaPath432 (hA.mul hB)).coeff i k ⟨j,p,q⟩=
      ((actualOldNativeMatchedDeltaPath432 hA).mul B).coeff i k ⟨j,p,q⟩+
      ((actualOldNativeMatchedColorPath432 hA).mul (actualOldNativeMatchedDeltaPath432 hB)).coeff i k ⟨j,p,q⟩:=by
  change A.coeff i j p*B.coeff j k q-A'.coeff i j (hA.shape i j p)*B'.coeff j k (hB.shape j k q)=
    (A.coeff i j p-A'.coeff i j (hA.shape i j p))*B.coeff j k q+
    A'.coeff i j (hA.shape i j p)*(B.coeff j k q-B'.coeff j k (hB.shape j k q))
  noncomm_ring

theorem actualOldNativeMatchedDeltaProductEntry432
    {A A':ActualCountableColorPath I J Read}{B B':ActualCountableColorPath J K Read}
    (hA:ActualOldNativeFixedCountableShape432 A A')(hB:ActualOldNativeFixedCountableShape432 B B')
    (i:I)(k:K)(c d:Fin 3):
    actualOldNativeColorPathEntryPrice432 (actualOldNativeMatchedDeltaPath432 (hA.mul hB)) i k c d≤
      actualOldNativeColorPathEntryPrice432 ((actualOldNativeMatchedDeltaPath432 hA).mul B) i k c d+
      actualOldNativeColorPathEntryPrice432 ((actualOldNativeMatchedColorPath432 hA).mul
        (actualOldNativeMatchedDeltaPath432 hB)) i k c d:=by
  let X:=(actualOldNativeMatchedDeltaPath432 hA).mul B
  let Y:=(actualOldNativeMatchedColorPath432 hA).mul (actualOldNativeMatchedDeltaPath432 hB)
  unfold actualOldNativeColorPathEntryPrice432
  change (∑'p:(A.mul B).Path i k,ENNReal.ofReal ((A.mul B).weight i k p*
    ‖(actualOldNativeMatchedDeltaPath432 (hA.mul hB)).coeff i k p c d‖))≤
     (∑'p:(A.mul B).Path i k,ENNReal.ofReal ((A.mul B).weight i k p*‖X.coeff i k p c d‖))+
     (∑'p:(A.mul B).Path i k,ENNReal.ofReal ((A.mul B).weight i k p*‖Y.coeff i k p c d‖))
  rw [←ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  rintro ⟨j,p,q⟩
  rw [actualOldNativeMatchedDeltaProductLeaf432 hA hB]
  change ENNReal.ofReal (_*‖X.coeff i k ⟨j,p,q⟩ c d+Y.coeff i k ⟨j,p,q⟩ c d‖)≤_
  let w:=(A.mul B).weight i k ⟨j,p,q⟩
  have hw:0≤w:=(A.mul B).weight_nonneg i k _
  rw [←ENNReal.ofReal_add (mul_nonneg hw (norm_nonneg _)) (mul_nonneg hw (norm_nonneg _)),←mul_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw)

theorem actualOldNativeMatchedDeltaProductRows432
    {A A':ActualCountableColorPath I J Read}{B B':ActualCountableColorPath J K Read}
    (hA:ActualOldNativeFixedCountableShape432 A A')(hB:ActualOldNativeFixedCountableShape432 B B')
    (a b da db:ℝ≥0∞)
    (ha:∀i,actualOldNativeColorPathRowPrice432 A' i≤a)(hb:∀j,actualOldNativeColorPathRowPrice432 B j≤b)
    (hda:∀i,actualOldNativeColorPathRowPrice432 (actualOldNativeMatchedDeltaPath432 hA) i≤da)
    (hdb:∀j,actualOldNativeColorPathRowPrice432 (actualOldNativeMatchedDeltaPath432 hB) j≤db)
    (i:I×Fin 3):
    actualOldNativeColorPathRowPrice432 (actualOldNativeMatchedDeltaPath432 (hA.mul hB)) i≤da*b+a*db:=by
  let X:=(actualOldNativeMatchedDeltaPath432 hA).mul B
  let Y:=(actualOldNativeMatchedColorPath432 hA).mul (actualOldNativeMatchedDeltaPath432 hB)
  have h0:actualOldNativeColorPathRowPrice432 (actualOldNativeMatchedDeltaPath432 (hA.mul hB)) i≤
      actualOldNativeColorPathRowPrice432 X i+actualOldNativeColorPathRowPrice432 Y i:=by
    unfold actualOldNativeColorPathRowPrice432 actualOldNativeColorPathMatrixPrice432
    rw [←ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum (fun k=>actualOldNativeMatchedDeltaProductEntry432 hA hB i.1 k.1 i.2 k.2)
  apply h0.trans
  apply add_le_add
  · exact (actualOldNativeColorPathRowMulPrice432 _ _ b hb i).trans (mul_le_mul_right' (hda i) _)
  · exact (actualOldNativeColorPathRowMulPrice432 _ _ db hdb i).trans
      (mul_le_mul_right' ((actualOldNativeMatchedRowPrice432 hA i).trans_le (ha i)) _)

theorem actualOldNativeMatchedDeltaProductCols432
    {A A':ActualCountableColorPath I J Read}{B B':ActualCountableColorPath J K Read}
    (hA:ActualOldNativeFixedCountableShape432 A A')(hB:ActualOldNativeFixedCountableShape432 B B')
    (a b da db:ℝ≥0∞)
    (ha:∀j,actualOldNativeColorPathColPrice432 A' j≤a)(hb:∀k,actualOldNativeColorPathColPrice432 B k≤b)
    (hda:∀j,actualOldNativeColorPathColPrice432 (actualOldNativeMatchedDeltaPath432 hA) j≤da)
    (hdb:∀k,actualOldNativeColorPathColPrice432 (actualOldNativeMatchedDeltaPath432 hB) k≤db)
    (k:K×Fin 3):
    actualOldNativeColorPathColPrice432 (actualOldNativeMatchedDeltaPath432 (hA.mul hB)) k≤da*b+a*db:=by
  let X:=(actualOldNativeMatchedDeltaPath432 hA).mul B
  let Y:=(actualOldNativeMatchedColorPath432 hA).mul (actualOldNativeMatchedDeltaPath432 hB)
  have h0:actualOldNativeColorPathColPrice432 (actualOldNativeMatchedDeltaPath432 (hA.mul hB)) k≤
      actualOldNativeColorPathColPrice432 X k+actualOldNativeColorPathColPrice432 Y k:=by
    unfold actualOldNativeColorPathColPrice432 actualOldNativeColorPathMatrixPrice432
    rw [←ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum (fun i=>actualOldNativeMatchedDeltaProductEntry432 hA hB i.1 k.1 i.2 k.2)
  apply h0.trans
  apply add_le_add
  · exact (actualOldNativeColorPathColMulPrice432 _ _ da hda k).trans (mul_le_mul_left' (hb k) _)
  · exact (actualOldNativeColorPathColMulPrice432 _ _ a (fun j=>(actualOldNativeMatchedColPrice432 hA j).trans_le (ha j)) k).trans
      (mul_le_mul_left' (hdb k) _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMatchedDeltaProductRows432
#print axioms Step17Source.Occupied.Marked.actualOldNativeMatchedDeltaProductCols432
