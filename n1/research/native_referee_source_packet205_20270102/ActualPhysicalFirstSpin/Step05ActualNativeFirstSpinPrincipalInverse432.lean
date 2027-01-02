import Step05ActualNativeFirstSpinPrincipalGram432
import ActualOldOrdinaryHistoryEndsAlias432

/-! Selected row/column of the inverse of the SAME actual first Gram,
using its true two-sided inverse identity at lifted zero. No inverse
of the projected subblock is independently substituted. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped BigOperators Matrix
noncomputable section

theorem actualFirstInverseSelectedRow432 {I:Type}[Fintype I][DecidableEq I]
    (A:Matrix I I ℂ)(hU:IsUnit A.det)(i j:I)(a:ℂ)(ha:a≠0)
    (h:∀q,A i q=if q=i then a else 0) :
    A⁻¹ i j=if j=i then a⁻¹ else 0 := by
  have he:=congrArg (fun B:Matrix I I ℂ=>B i j) (Matrix.mul_nonsing_inv A hU)
  change (∑q,A i q*A⁻¹ q j)=(1:Matrix I I ℂ) i j at he
  rw [Finset.sum_eq_single i] at he
  · rw [h,if_pos rfl] at he
    by_cases e:j=i
    · subst j
      rw [if_pos rfl]
      have hh : a*A⁻¹ i i=1 := by simpa using he
      calc
        A⁻¹ i i = 1/a := (eq_div_iff ha).mpr (by simpa [mul_comm] using hh)
        _ = a⁻¹ := one_div a
    · rw [if_neg e]
      have hh : a*A⁻¹ i j=0 := by simpa [Matrix.one_apply,Ne.symm e] using he
      exact (mul_eq_zero.mp hh).resolve_left ha
  · intro q _ hq; simp [h,hq]
  · simp

theorem actualFirstInverseSelectedColumn432 {I:Type}[Fintype I][DecidableEq I]
    (A:Matrix I I ℂ)(hU:IsUnit A.det)(i j:I)(a:ℂ)(ha:a≠0)
    (h:∀q,A q i=if q=i then a else 0) :
    A⁻¹ j i=if j=i then a⁻¹ else 0 := by
  have he:=congrArg (fun B:Matrix I I ℂ=>B j i) (Matrix.nonsing_inv_mul A hU)
  change (∑q,A⁻¹ j q*A q i)=(1:Matrix I I ℂ) j i at he
  rw [Finset.sum_eq_single i] at he
  · rw [h,if_pos rfl] at he
    by_cases e:j=i
    · subst j
      rw [if_pos rfl]
      have hh : A⁻¹ i i*a=1 := by simpa using he
      calc
        A⁻¹ i i = 1/a := (eq_div_iff ha).mpr hh
        _ = a⁻¹ := one_div a
    · rw [if_neg e]
      have hh : A⁻¹ j i*a=0 := by simpa [Matrix.one_apply,e] using he
      exact (mul_eq_zero.mp hh).resolve_right ha
  · intro q _ hq; simp [h,hq]
  · simp

theorem actualFirstSpinGramInversePlusRow432 (s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hm:1≤s.J-1)(i:Fin 4)(hi:i.val<2)
    (hU:IsUnit (actualOldOrdinaryHistoryGramAlias432 s tail 0).det)
    (z:ActualOldOrdinaryCompression432 s.L) :
    (actualOldOrdinaryHistoryGramAlias432 s tail 0)⁻¹
      (actualFirstSpinPlusCompression432 s i hi) z =
        if z=actualFirstSpinPlusCompression432 s i hi then
          (actualFirstSpinAmp432 s^2)⁻¹ else 0 :=
  actualFirstInverseSelectedRow432 _ hU _ z _ (pow_ne_zero _ (actualFirstSpinAmpNe432 s))
    (actualFirstSpinGramPlusRow432 s tail hm i hi)

theorem actualFirstSpinGramInverseMinusColumn432 (s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hm:1≤s.J-1)(i:Fin 4)(hi : (2 : ℕ) ≤ i.val)
    (hU:IsUnit (actualOldOrdinaryHistoryGramAlias432 s tail 0).det)
    (z:ActualOldOrdinaryCompression432 s.L) :
    (actualOldOrdinaryHistoryGramAlias432 s tail 0)⁻¹ z
      (actualFirstSpinMinusCompression432 s i hi) =
        if z=actualFirstSpinMinusCompression432 s i hi then
          (actualFirstSpinAmp432 s^2)⁻¹ else 0 :=
  actualFirstInverseSelectedColumn432 _ hU _ z _ (pow_ne_zero _ (actualFirstSpinAmpNe432 s))
    (actualFirstSpinGramMinusColumn432 s tail hm i hi)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstSpinGramInversePlusRow432
#print axioms Step17Source.Occupied.Marked.actualFirstSpinGramInverseMinusColumn432
