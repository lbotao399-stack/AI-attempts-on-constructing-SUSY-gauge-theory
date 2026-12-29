import XuGap.OriginalShortLocalEntry851
namespace XuGap.NativeSchwartz
noncomputable section
open Matrix
open scoped BigOperators Matrix ComplexOrder
variable {I J:Type*}[Fintype I][Fintype J]
/-- The complete rectangular frames live on the same actual fixed
target. The difference, not either full frame, has a total entry cost. -/
theorem originalShortLocalGramEntry851
    (A B:Matrix I J ℂ)(c:ℝ)
    (hA:∀ j,∑ i,‖A i j‖≤c)
    (hB:∀ j,∑ i,‖B i j‖≤c):
    originalShortEntryTotal851 (A*Aᴴ-B*Bᴴ)≤
      2*c*originalShortEntryTotal851 (A-B):=by
  have e:A*Aᴴ-B*Bᴴ=(A-B)*Aᴴ+B*(A-B)ᴴ:=by
    rw [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [e]
  have h1:=originalShortEntryTotal_mulRight851 (A-B) Aᴴ c
      (fun j=>by simpa only [Matrix.conjTranspose_apply,Complex.star_def,Complex.norm_conj] using hA j)
  have h2:=originalShortEntryTotal_mulLeft851 B (A-B)ᴴ c hB
  rw [originalShortEntryTotal_adj851] at h2
  have hh:=originalShortEntryTotal_add851 ((A-B)*Aᴴ) (B*(A-B)ᴴ)
  linarith only [hh,h1,h2]
variable [DecidableEq I]
/-- Actual relative scalar bound from original local changed frame and
unchanged uniform column budget, with the target floors established
on the two original complete compatible charts. -/
theorem originalShortLocalRectPaired851
    (A B:Matrix I J ℂ)(κ c:ℝ)(hκ:0<κ)
    (hA:(A*Aᴴ-(κ:ℂ)•(1:Matrix I I ℂ)).PosSemidef)
    (hB:(B*Bᴴ-(κ:ℂ)•(1:Matrix I I ℂ)).PosSemidef)
    (hAc:∀ j,∑ i,‖A i j‖≤c)
    (hBc:∀ j,∑ i,‖B i j‖≤c):
    |Real.log (A*Aᴴ).det.re/2-Real.log (B*Bᴴ).det.re/2|≤
      κ⁻¹*c*originalShortEntryTotal851 (A-B):=by
  have h:=originalShortPairedGramRelative851 (B*Bᴴ) (A*Aᴴ) κ hκ hB hA
  have he:(∑ i,∑ j,‖(A*Aᴴ-B*Bᴴ) j i‖)=
      originalShortEntryTotal851 (A*Aᴴ-B*Bᴴ):=by
    unfold originalShortEntryTotal851
    exact Finset.sum_comm
  rw [he] at h
  have hh:=mul_le_mul_of_nonneg_left
    (originalShortLocalGramEntry851 A B c hAc hBc)
    (show 0≤κ⁻¹/2 by positivity)
  calc
    _≤(κ⁻¹/2)*originalShortEntryTotal851 (A*Aᴴ-B*Bᴴ):=h
    _≤(κ⁻¹/2)*(2*c*originalShortEntryTotal851 (A-B)):=hh
    _=_:=by ring
#print axioms originalShortLocalGramEntry851
#print axioms originalShortLocalRectPaired851
end
end XuGap.NativeSchwartz
