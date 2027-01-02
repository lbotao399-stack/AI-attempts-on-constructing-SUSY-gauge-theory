import ActualOldNativeFirstPhysicalFixedObserver432
import ActualOldNativeColorPathRowColPrice432
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 XuGap.ActualGeneratedComponentIntegrated851
open scoped BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 1700000
set_option quotPrecheck false
variable {Z I J K Q Read:Type}
variable (A:ActualCountableColorPath I J Read)(B:Z→ActualCountableColorPath I J Read)
variable (h:∀z,ActualOldNativeFixedCountableShape432 A (B z))
variable (F:∀i j,Finset (A.Path i j))(f:K≃I×Fin 3)(g:Q≃J×Fin 3)
local notation "P" => actualOldNativeHeldFixedShapePath432 A B h F f g

/-- Every retained complete path is one actual old path under the
shape equivalence; all real price factors are nonnegative. No
replacement of the complete block by an evaluated matrix absolute. -/
theorem actualHeldFinitePathEntryPriceLe432(z:Z)(i:K)(j:Q):
    ENNReal.ofReal (absPrice ((P).at z) i j)≤actualOldNativeColorPathMatrixPrice432 (B z) (f i) (g j):=by
  letI:=(P).shape.finite i j
  change ENNReal.ofReal (∑p:(P).shape.Path i j,‖(P).coeff z i j p‖*(P).shape.weight i j p)≤_
  rw [ENNReal.ofReal_sum_of_nonneg (fun p _=>mul_nonneg (norm_nonneg _) ((P).shape.weight_nonneg i j p))]
  rw [←tsum_fintype (L := SummationFilter.unconditional _) (fun p:(P).shape.Path i j=>ENNReal.ofReal (‖(P).coeff z i j p‖*(P).shape.weight i j p))]
  let e:(P).shape.Path i j→(B z).Path (f i).1 (g j).1:=fun p=>(h z).shape (f i).1 (g j).1 p.1
  have hi:Function.Injective e:=(h z).shape (f i).1 (g j).1 |>.injective.comp Subtype.val_injective
  have he:∀p:(P).shape.Path i j,
      ENNReal.ofReal (‖(P).coeff z i j p‖*(P).shape.weight i j p)=
      ENNReal.ofReal ((B z).weight (f i).1 (g j).1 (e p)*‖(B z).coeff (f i).1 (g j).1 (e p) (f i).2 (g j).2‖):=by
    intro p
    change ENNReal.ofReal (‖(B z).coeff (f i).1 (g j).1 (e p) (f i).2 (g j).2‖*A.weight (f i).1 (g j).1 p.1)=_
    rw [(h z).sameWeight (f i).1 (g j).1 p.1,mul_comm]
  simp_rw [he]
  exact ENNReal.tsum_comp_le_tsum_of_injective hi _

variable [Fintype K][Fintype Q]
theorem actualHeldFinitePathRowPriceLe432(z:Z)(r:ℝ)(hr:0≤r)
    (hR:∀i,actualOldNativeColorPathRowPrice432 (B z) i≤ENNReal.ofReal r):
    PathRow ((P).at z) r:=by
  intro i
  apply (ENNReal.ofReal_le_ofReal_iff hr).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>absPrice_nonneg _ _ _)]
  calc
    _≤∑j:Q,actualOldNativeColorPathMatrixPrice432 (B z) (f i) (g j):=
      Finset.sum_le_sum (fun j _=>actualHeldFinitePathEntryPriceLe432 A B h F f g z i j)
    _≤actualOldNativeColorPathRowPrice432 (B z) (f i):=by
      rw [←tsum_fintype (L := SummationFilter.unconditional _) (fun j:Q=>actualOldNativeColorPathMatrixPrice432 (B z) (f i) (g j))]
      exact ENNReal.tsum_comp_le_tsum_of_injective g.injective _
    _≤ENNReal.ofReal r:=hR (f i)

theorem actualHeldFinitePathColPriceLe432(z:Z)(r:ℝ)(hr:0≤r)
    (hC:∀j,actualOldNativeColorPathColPrice432 (B z) j≤ENNReal.ofReal r):
    PathRow (transposePath ((P).at z)) r:=by
  intro j
  rw [absPrice_transposePath]
  change (∑ i:K,absPrice ((P).at z) i j)≤r
  apply (ENNReal.ofReal_le_ofReal_iff hr).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>absPrice_nonneg _ _ _)]
  calc
    _≤∑i:K,actualOldNativeColorPathMatrixPrice432 (B z) (f i) (g j):=
      Finset.sum_le_sum (fun i _=>actualHeldFinitePathEntryPriceLe432 A B h F f g z i j)
    _≤actualOldNativeColorPathColPrice432 (B z) (g j):=by
      rw [←tsum_fintype (L := SummationFilter.unconditional _) (fun i:K=>actualOldNativeColorPathMatrixPrice432 (B z) (f i) (g j))]
      exact ENNReal.tsum_comp_le_tsum_of_injective f.injective _
    _≤ENNReal.ofReal r:=hC (g j)

theorem actualHeldFinitePathBothPriceLe432(z:Z)(r:ℝ)(hr:0≤r)
    (hR:∀i,actualOldNativeColorPathRowPrice432 (B z) i≤ENNReal.ofReal r)
    (hC:∀j,actualOldNativeColorPathColPrice432 (B z) j≤ENNReal.ofReal r):
    PathBoth ((P).at z) r:=
  ⟨actualHeldFinitePathRowPriceLe432 A B h F f g z r hr hR,
    actualHeldFinitePathColPriceLe432 A B h F f g z r hr hC⟩
#print axioms actualHeldFinitePathEntryPriceLe432
#print axioms actualHeldFinitePathBothPriceLe432
end
end Step17Source.Occupied.Marked
