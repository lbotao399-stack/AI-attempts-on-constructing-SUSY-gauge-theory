import ActualOldActualWickSignedCharge432
import ActualComparisonCanonicalCAR432

/-! Literal whole comparison half-CAR source: every nonzero
contraction has opposite type, so exact canonical symbol
preserves charge, including every repeated coordinate and
zero branch. Region sums are not reordered. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualWickOrderedRecords851
open OriginalActualThreeListArgumentMatrices948
noncomputable section
open scoped BigOperators
variable {F:Type}[DecidableEq F][Fintype F][LinearOrder (SignedSlot F)]
local notation "O"=>SignedSlot F

theorem actualOldExteriorChargeAdd432(ch:O→ZMod 4)(q:ZMod 4)
    (x y:ExteriorAlgebra ℂ (O→₀ℂ))
    (hx:actualOldExteriorCharge432 ch q x)(hy:actualOldExteriorCharge432 ch q y):
    actualOldExteriorCharge432 ch q (x+y):=by
  intro A hn
  by_contra hq
  apply hn
  rw [map_add]
  have h1:actualOutputCoefficient A x=0:=by by_contra h;exact hq (hx A h)
  have h2:actualOutputCoefficient A y=0:=by by_contra h;exact hq (hy A h)
  simp [h1,h2]

theorem actualOldHalfCARCharge432(i j:O)(h:actualComparisonHalfCAR i j≠0):
    actualOldSignedCharge432 i+actualOldSignedCharge432 j=0:=by
  cases i <;> cases j <;> simp [actualComparisonHalfCAR,actualOldSignedCharge432] at h ⊢

theorem actualOldWholeComparisonCanonicalCharge432(w:List O):
    actualOldExteriorCharge432 actualOldSignedCharge432
      (w.map actualOldSignedCharge432).sum (actualComparisonCanonicalSymbol w):=by
  have hBasis:∀i j,(signedBasis O i) j≠0→actualOldSignedCharge432 j=actualOldSignedCharge432 i:=by
    intro i j hj
    have he:j=i:=by
      by_contra hh
      exact hj (by simp [signedBasis,Finsupp.single_apply,hh,Ne.symm hh])
    rw [he]
  have hl:∀ps:List (O×O),pairProduct actualComparisonHalfCAR ps≠0→
      ∀p∈ps,actualComparisonHalfCAR p.1 p.2≠0:=by
    intro ps hn p hp hz
    apply hn
    unfold pairProduct
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨p,hp,hz⟩
  have hsum:∀ts:List (WickRecord O),(∀t∈ts,t∈actualWickRecords w)→
      actualOldExteriorCharge432 actualOldSignedCharge432 (w.map actualOldSignedCharge432).sum
        (recordsValue (signedBasis O) actualComparisonHalfCAR ts):=by
    intro ts
    induction ts with
    | nil=>intro _;exact actualOldExteriorChargeZero432 _ _
    | cons t ts ih=>
      intro ht
      simp only [recordsValue,List.map_cons,List.sum_cons]
      exact actualOldExteriorChargeAdd432 _ _ _ _
        (actualOldActualWickRecordLiveCharge432 actualOldSignedCharge432 actualOldSignedCharge432
          (signedBasis O) actualComparisonHalfCAR hBasis w t (ht t (by simp))
          (fun p _ hn=>actualOldHalfCARCharge432 p.1 p.2 hn) (hl t.pairs))
        (ih (fun p hp=>ht p (by simp [hp])))
  rw [actualComparisonCanonicalSymbol_exact,←actualThreeListWickRecords]
  exact hsum _ (fun _ h=>h)

end
end Step17Source.Occupied.Marked
