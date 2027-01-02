import ActualOldOrdinaryOriginalStationaryBMass432
/-! Exact original mixed row AF/AG identity versus actual S/S.adj
with complex wave e^(z/2). Complete column mass pays the two
physical selected subtype rosters, not their cardinality. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable
variable {N M:ℕ}[NeZero N][NeZero M]{Read:Type}

theorem actualOldOrdinaryPositiveSubtypeTsum432{I:Type}(p:I→Prop)(f:I→ℝ≥0∞):
    (∑'i:{i//p i},f i.val)≤∑'i:I,f i:=by
  exact ENNReal.tsum_comp_le_tsum_of_injective (f:=fun i:{i:I//p i}=>i.val) Subtype.val_injective f

theorem actualOldOrdinaryOriginalColorAFEntryMass432
    (S:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (z:ℂ)(i:ActualOldOrdinaryOriginalCompression432 N M)(j:ActualOldOrdinaryOriginalNativeSpin432 N)(c d:Fin 3):
    (actualOldOrdinaryOriginalColorAF432 S z).positiveEntryMass i j c d=
      match i with
      | .inl f=>(ActualCountableColorPath.one:ActualOldOrdinaryOriginalFineBank432 N Read).positiveEntryMass f.val j c d
      | .inr g=>(S.adj.scale (Complex.exp (z/2))).positiveEntryMass g.val j c d:=by cases i <;> rfl

theorem actualOldOrdinaryOriginalColorAGEntryMass432
    (S:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (z:ℂ)(i:ActualOldOrdinaryOriginalCompression432 N M)(j:ActualOldOrdinaryOriginalNativeSpin432 M)(c d:Fin 3):
    (actualOldOrdinaryOriginalColorAG432 S z).positiveEntryMass i j c d=
      match i with
      | .inl f=>(S.scale (Complex.exp (z/2))).positiveEntryMass f.val j c d
      | .inr g=>(ActualCountableColorPath.one:ActualOldOrdinaryOriginalFineBank432 M Read).positiveEntryMass g.val j c d:=by cases i <;> rfl

theorem actualOldOrdinaryOriginalColorAFMass432
    (S:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (z:ℂ)(b:ℝ≥0∞)(hSr:∀x c,S.positiveRowMass x c≤b)(hSc:∀y c,S.positiveColumnMass y c≤b)
    (i:ActualOldOrdinaryOriginalCompression432 N M)(j:ActualOldOrdinaryOriginalNativeSpin432 N)(c d:Fin 3):
    let A:=actualOldOrdinaryOriginalColorAF432 S z
    let C:=1+ENNReal.ofReal ‖Complex.exp (z/2)‖*b
    A.positiveRowMass i c≤C ∧ A.positiveColumnMass j d≤C:=by
  constructor
  · cases i with
    | inl f=>
      change (ActualCountableColorPath.one:ActualOldOrdinaryOriginalFineBank432 N Read).positiveRowMass f.val c≤_
      rw [ActualCountableColorPath.positiveRowMass_one]
      exact le_self_add
    | inr g=>
      change (S.adj.scale (Complex.exp (z/2))).positiveRowMass g.val c≤_
      rw [ActualCountableColorPath.positiveRowMass_scale,ActualCountableColorPath.positiveRowMass_adj]
      exact (mul_le_mul_left' (hSc g.val c) _).trans le_add_self
  · unfold ActualCountableColorPath.positiveColumnMass
    have he: (∑'i:ActualOldOrdinaryOriginalCompression432 N M,∑'c:Fin 3,
        (actualOldOrdinaryOriginalColorAF432 S z).positiveEntryMass i j c d)=
      (∑'f:ActualOldOrdinaryOriginalFinePlus432 N,∑'c:Fin 3,
        (ActualCountableColorPath.one:ActualOldOrdinaryOriginalFineBank432 N Read).positiveEntryMass f.val j c d)+
      (∑'g:ActualOldOrdinaryOriginalCoarseMinus432 M,∑'c:Fin 3,
        (S.adj.scale (Complex.exp (z/2))).positiveEntryMass g.val j c d):=by
      exact ENNReal.summable.tsum_sum ENNReal.summable
    rw [he]
    apply add_le_add
    · exact (actualOldOrdinaryPositiveSubtypeTsum432 _ _).trans_eq (ActualCountableColorPath.positiveColumnMass_one j d)
    · refine (actualOldOrdinaryPositiveSubtypeTsum432 (fun g:ActualOldOrdinaryOriginalNativeSpin432 M=>2≤g.2.val) (fun i=>∑'c:Fin 3,(S.adj.scale (Complex.exp (z/2))).positiveEntryMass i j c d)).trans ?_
      change (S.adj.scale (Complex.exp (z/2))).positiveColumnMass j d≤_
      rw [ActualCountableColorPath.positiveColumnMass_scale,ActualCountableColorPath.positiveColumnMass_adj]
      exact mul_le_mul_left' (hSr j d) _

theorem actualOldOrdinaryOriginalColorAGMass432
    (S:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (z:ℂ)(b:ℝ≥0∞)(hSr:∀x c,S.positiveRowMass x c≤b)(hSc:∀y c,S.positiveColumnMass y c≤b)
    (i:ActualOldOrdinaryOriginalCompression432 N M)(j:ActualOldOrdinaryOriginalNativeSpin432 M)(c d:Fin 3):
    let A:=actualOldOrdinaryOriginalColorAG432 S z
    let C:=1+ENNReal.ofReal ‖Complex.exp (z/2)‖*b
    A.positiveRowMass i c≤C ∧ A.positiveColumnMass j d≤C:=by
  constructor
  · cases i with
    | inl f=>
      change (S.scale (Complex.exp (z/2))).positiveRowMass f.val c≤_
      rw [ActualCountableColorPath.positiveRowMass_scale]
      exact (mul_le_mul_left' (hSr f.val c) _).trans le_add_self
    | inr g=>
      change (ActualCountableColorPath.one:ActualOldOrdinaryOriginalFineBank432 M Read).positiveRowMass g.val c≤_
      rw [ActualCountableColorPath.positiveRowMass_one]
      exact le_self_add
  · unfold ActualCountableColorPath.positiveColumnMass
    have he: (∑'i:ActualOldOrdinaryOriginalCompression432 N M,∑'c:Fin 3,
        (actualOldOrdinaryOriginalColorAG432 S z).positiveEntryMass i j c d)=
      (∑'f:ActualOldOrdinaryOriginalFinePlus432 N,∑'c:Fin 3,
        (S.scale (Complex.exp (z/2))).positiveEntryMass f.val j c d)+
      (∑'g:ActualOldOrdinaryOriginalCoarseMinus432 M,∑'c:Fin 3,
        (ActualCountableColorPath.one:ActualOldOrdinaryOriginalFineBank432 M Read).positiveEntryMass g.val j c d):=by
      exact ENNReal.summable.tsum_sum ENNReal.summable
    rw [he,add_comm]
    apply add_le_add
    · exact (actualOldOrdinaryPositiveSubtypeTsum432 _ _).trans_eq (ActualCountableColorPath.positiveColumnMass_one j d)
    · refine (actualOldOrdinaryPositiveSubtypeTsum432 (fun f:ActualOldOrdinaryOriginalNativeSpin432 N=>f.2.val<2) (fun i=>∑'c:Fin 3,(S.scale (Complex.exp (z/2))).positiveEntryMass i j c d)).trans ?_
      change (S.scale (Complex.exp (z/2))).positiveColumnMass j d≤_
      rw [ActualCountableColorPath.positiveColumnMass_scale]
      exact mul_le_mul_left' (hSc j d) _
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryPositiveSubtypeTsum432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalColorAFEntryMass432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalColorAGEntryMass432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalColorAFMass432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalColorAGMass432
