import OriginalActualAnnularAffineReserve851
import OriginalActualOwnerLossPartition851
import OriginalActualPhysicalRowPriceBinding851

/-! Actual six physical row preliminary ABSOLUTE prices on a true
remote selected weak chart, not just the lower annular owner loss.
Use existing exact annular square identities and local defect donor;
the actual selected affine row and physical chord values are retained.
No numerical low-degree source inferred from these receivers. -/
namespace XuGap.ActualAnnularAffineReserve851
open ActualPhysicalRowPriceBinding851 ActualPhysicalRowsBuild851
  ActualPhysicalRowPointwisePrice851 ActualNativeCurvatureChord851 ActualSixPhysicalRows851
  ActualOwnerLossPartition851
open scoped BigOperators Matrix
open Matrix
noncomputable section

theorem actualSquareDifferenceAbs432(a b A E:ℝ)(hA:0≤A)
    (ha:|a|≤A)(hb:|b|≤A)(he:|a-b|≤E):
    |a^2/2-b^2/2|≤A*E:=by
  have h1:=squareDifferenceLower a b A E hA ha hb he
  have h2:=squareDifferenceLower b a A E hA hb ha (by simpa [abs_sub_comm] using he)
  exact abs_le.mpr ⟨h1,by linarith only [h2]⟩

variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq C]{n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))

/-- Every remote fine row has actual selected affine square.
Keep the exact actual chord quartic from the true direct row. -/
theorem actualRemoteFineAffineAbs432(p:F)(aff:Fin 2→Fin 3→ℝ)(A E:ℝ)
    (hcd:0≤X.cd)(hweak:chord(X.fineGroup p)≤X.t)(hm:X.eval.mask p=true)
    (hA:0≤A)(hTrue:∀i c,|trueFineResidual X p i c|≤A)
    (hAff:∀i c,|aff i c|≤A)(hErr:∀i c,|trueFineResidual X p i c-aff i c|≤E):
    |fineEnergy X.eval p-(∑i:Fin 2,∑c:Fin 3,(aff i c)^2)/2|≤
      6*A*E+X.cd*chord(X.fineGroup p)^4/8:=by
  rw [actualAnnularFineSquare X p hcd hweak hm]
  have heq:((∑i:Fin 2,∑c:Fin 3,(trueFineResidual X p i c)^2)/2+
      X.cd*chord(X.fineGroup p)^4/8)-(∑i:Fin 2,∑c:Fin 3,(aff i c)^2)/2=
      (∑i:Fin 2,∑c:Fin 3,((trueFineResidual X p i c)^2/2-(aff i c)^2/2))+
      X.cd*chord(X.fineGroup p)^4/8:=by
    simp only [Finset.sum_sub_distrib,←Finset.sum_div]
    ring
  rw [heq]
  calc
    _≤|∑i:Fin 2,∑c:Fin 3,((trueFineResidual X p i c)^2/2-(aff i c)^2/2)|+
      |X.cd*chord(X.fineGroup p)^4/8|:=abs_add_le _ _
    _≤(∑i:Fin 2,∑c:Fin 3,A*E)+X.cd*chord(X.fineGroup p)^4/8:=by
      rw [abs_of_nonneg (by positivity:0≤X.cd*chord(X.fineGroup p)^4/8)]
      apply add_le_add_right
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun c _=>actualSquareDifferenceAbs432 _ _ A E hA
          (hTrue i c) (hAff i c) (hErr i c)))
    _=_:=by simp [Finset.sum_const,nsmul_eq_mul];ring

theorem actualRemoteNoiseAffineAbs432(b:B)(aff:Fin 3→ℝ)(A E:ℝ)
    (hκ:0≤X.κ)(hA:0≤A)(hTrue:∀c,|trueNoiseResidual X b c|≤A)
    (hAff:∀c,|aff c|≤A)(hErr:∀c,|trueNoiseResidual X b c-aff c|≤E):
    |noiseEnergy X.eval b-(∑c:Fin 3,(aff c)^2)/2|≤
      3*A*E+X.κ*chord(X.noiseGroup b)^4/8:=by
  rw [actualAnnularNoiseSquare X b hκ]
  have heq:((∑c:Fin 3,(trueNoiseResidual X b c)^2)/2+
      X.κ*chord(X.noiseGroup b)^4/8)-(∑c:Fin 3,(aff c)^2)/2=
      (∑c:Fin 3,((trueNoiseResidual X b c)^2/2-(aff c)^2/2))+
      X.κ*chord(X.noiseGroup b)^4/8:=by
    simp only [Finset.sum_sub_distrib,←Finset.sum_div]
    ring
  rw [heq]
  calc
    _≤|∑c:Fin 3,((trueNoiseResidual X b c)^2/2-(aff c)^2/2)|+
      |X.κ*chord(X.noiseGroup b)^4/8|:=abs_add_le _ _
    _≤(∑c:Fin 3,A*E)+X.κ*chord(X.noiseGroup b)^4/8:=by
      rw [abs_of_nonneg (by positivity:0≤X.κ*chord(X.noiseGroup b)^4/8)]
      apply add_le_add_right
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun c _=>actualSquareDifferenceAbs432 _ _ A E hA
          (hTrue c) (hAff c) (hErr c)))
    _=_:=by simp [Finset.sum_const,nsmul_eq_mul];ring

theorem actualRemoteCoarseQuarticAbs432(q:C)(hcd:0≤X.cdc)
    (hweak:chord(X.coarseGroup q)≤X.tc):
    |coarseEnergy X.eval q|=X.cdc*chord(X.coarseGroup q)^4/8:=by
  rw [evalCoarseRow X q hcd,physicalCoarseSmall _ _ _ _ hweak,Real.sq_sqrt hcd]
  rw [show -X.cdc*chord(X.coarseGroup q)^4/8=-(X.cdc*chord(X.coarseGroup q)^4/8) by ring,
    abs_neg,abs_of_nonneg (by positivity)]

theorem actualRemoteMismatchAbs432(q:C)(V E:ℝ)(hV:0≤V)
    (hcarry:∀i:Fin 2,∀c:Fin 3,|carry X.eval (q,i,c)|≤V)
    (hErr:∀i:Fin 2,∀c:Fin 3,
      |(X.eval.Mᵀ*ᵥ eAll X.eval) (q,i,c)-X.eval.coarse (q,i,c)|≤E):
    |mismatchEnergy X.eval q|≤6*V*E:=by
  unfold mismatchEnergy
  calc
    _≤∑i:Fin 2,|∑c:Fin 3,carry X.eval (q,i,c)*
      ((X.eval.Mᵀ*ᵥ eAll X.eval) (q,i,c)-X.eval.coarse (q,i,c))|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑i:Fin 2,∑c:Fin 3,V*E:=by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro c _
      rw [abs_mul]
      exact mul_le_mul (hcarry i c) (hErr i c) (abs_nonneg _) hV
    _=_:=by simp [Finset.sum_const,nsmul_eq_mul];ring

theorem actualRemoteComplementAbs432(k:K)(B0:ℝ)(hB:0≤B0)
    (hC:|compl X.eval k|≤B0):
    |complementEnergy X.eval k|≤B0^2/2:=by
  unfold complementEnergy
  rw [abs_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hC 2

end
end XuGap.ActualAnnularAffineReserve851
