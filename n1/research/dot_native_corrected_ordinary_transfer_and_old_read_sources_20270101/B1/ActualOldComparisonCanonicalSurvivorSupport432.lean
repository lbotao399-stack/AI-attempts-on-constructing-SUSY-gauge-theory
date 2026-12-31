import ActualOldComparisonOwnedSurvivorFirst432
import OriginalActualExteriorCoefficientRead851
import ActualComparisonCanonicalCAR432

/-! Every surviving canonical comparison basis coordinate is an
ACTUAL original sign occurrence. Complete half-CAR recursive
Wick records only delete pairs, then canonical exterior sorting
permutes opens. This justifies the literal Regions §2 first
occurrence decoder, without a fabricated surviving label. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualWickOrderedRecords851 XuGap.ActualExteriorCoefficientRead851
  XuGap.ActualCanonicalOpenWord851
open OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {S:Type}

theorem actualOldFirstContractOpensSubset432 (i:S)(w:List S)
    (t:WickRecord S)(ht:t∈firstContractRecords i w):
    ∀a∈t.opens,a∈w:=by
  induction w generalizing t with
  | nil=>simp [firstContractRecords] at ht
  | cons j js ih=>
    simp only [firstContractRecords,List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨q,hq,rfl⟩
    · intro a ha;exact List.mem_cons_of_mem _ ha
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · simp
      · exact List.mem_cons_of_mem _ (ih q hq a ha)

theorem actualOldWickRecordOpensSubset432 (w:List S)(t:WickRecord S)
    (ht:t∈actualWickRecords w):∀a∈t.opens,a∈w:=by
  induction w generalizing t with
  | nil=>simp [actualWickRecords] at ht;subst t;simp
  | cons i w ih=>
    obtain ⟨q,hq,ht⟩:=List.mem_flatMap.mp ht
    simp only [extendFirstRecord,List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨p,hp,rfl⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · simp
      · exact List.mem_cons_of_mem _ (ih q hq a ha)
    · intro a ha
      exact List.mem_cons_of_mem _ (ih q hq a (actualOldFirstContractOpensSubset432 i q.opens p hp a ha))

variable {F:Type}[DecidableEq F][LinearOrder (SignedSlot F)]
local notation "S0"=>SignedSlot F

theorem actualOldCanonicalOpenCoeffNonzeroMem432 (w:List S0)(C:Finset S0)
    (h:actualOutputCoefficient C (openProduct (signedBasis S0) w)≠0):
    ∀a∈C,a∈w:=by
  rw [actualCanonicalCoefficient] at h
  cases he:actualCanonicalOpen w with
  | none=>simp [he] at h
  | some zv=>
    rcases zv with ⟨z,v⟩
    have hv:v.toFinset=C:=by
      by_contra hn;simp [he,hn] at h
    have hp: v.Perm w:=(actualCanonicalOpenData w z v he).2.1
    intro a ha
    apply hp.mem_iff.mp
    exact List.mem_toFinset.mp (hv.symm ▸ ha)

theorem actualOldComparisonCanonicalSurvivingSubset432 (w:List S0)(C:Finset S0)
    (h:actualOutputCoefficient C (actualComparisonCanonicalSymbol w)≠0):
    C⊆w.toFinset:=by
  classical
  intro a ha
  apply List.mem_toFinset.mpr
  by_contra hNo
  apply h
  rw [actualComparisonCanonicalSymbol_exact,←actualThreeListWickRecords actualComparisonHalfCAR]
  unfold recordsValue
  rw [map_list_sum]
  apply List.sum_eq_zero
  intro q hq
  simp only [List.mem_map] at hq
  obtain ⟨t,ht,rfl⟩:=hq
  unfold evaluateRecord
  rw [map_smul]
  have hz:actualOutputCoefficient C (openProduct (signedBasis S0) t.opens)=0:=by
    by_contra hn
    exact hNo (actualOldWickRecordOpensSubset432 w t ht a
      (actualOldCanonicalOpenCoeffNonzeroMem432 t.opens C hn a ha))
  simp [hz]

variable {Read Chart Region:Type}[Fintype F][LinearOrder F]
def actualOldComparisonActualSurvivorRegion432
    (w:ActualOldOwnedPricedWord432 F Read Chart Region)(C:Finset S0)
    (h:actualOutputCoefficient C (actualComparisonCanonicalSymbol w.value.raw)≠0)(a:↥C):Region:=
  actualOldComparisonSurvivorRegion432 w a.val
    (List.mem_toFinset.mp (actualOldComparisonCanonicalSurvivingSubset432 w.value.raw C h a.property))

end
end Step17Source.Occupied.Marked
