import OriginalActualNativeOwnerRawReserve851
import OriginalActualUnaffectedMismatch851
import OriginalActualUnaffectedDefect851

/-! Actual original (10.12–14) loss: affected anchors and unaffected
common weak numerical charts are disjoint. Coarse large loss allowed
only in affected set from real comparison box. Small coarse quartic
loss, mismatch and defect on unaffected rows use their true caps. -/
namespace XuGap.ActualOwnerLossPartition851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualSixPhysicalRows851 ActualNativeOwnerRawReserve851 ActualUnaffectedMismatch851
 ActualOwnerMismatchDefectPrice851
open scoped BigOperators Matrix
open Matrix
noncomputable section
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
 [DecidableEq F] [DecidableEq C] {n m:ℕ} [NeZero n] [NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq C] [NeZero n] in
theorem unaffectedCoarseLoss (δ:ℝ)(hcd:0≤X.cdc)(_htc:0≤X.tc)(q:C)
    (hnotLarge:chord (X.coarseGroup q)≤δ):
    coarseLoss X δ q≤X.cdc*X.tc^4/8:=by
  unfold coarseLoss
  by_cases h:chord (X.coarseGroup q)≤X.tc
  · rw [if_pos h]
    have hp:=pow_le_pow_left₀ (Real.sqrt_nonneg _) h 4
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hcd) (by norm_num)
  · rw [if_neg h,if_pos hnotLarge]
    positivity

omit [DecidableEq F] in
/-- The actual defect bound queries only the six slots at this row. -/
theorem actualDefectLocalEnergy (V Bdef:ℝ)(hV:0≤V)
    (hCarry:∀ q:CC C,|carry X.eval q|≤V)(q:C)
    (hRow:∀ i:Fin 2,∀ c:Fin 3,∑ p:CC C,|defectMatrix X.eval (q,i,c) p|≤Bdef):
    |defectEnergy X.eval q|≤3*V^2*Bdef:=by
  have hcoord(i:Fin 2)(c:Fin 3):|((defectMatrix X.eval)*ᵥcarry X.eval) (q,i,c)|≤Bdef*V:=by
    unfold Matrix.mulVec dotProduct
    calc
      _≤∑ p:CC C,|defectMatrix X.eval (q,i,c) p*carry X.eval p|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑ p:CC C,|defectMatrix X.eval (q,i,c) p| * V:=by
        simp only [abs_mul]
        exact Finset.sum_le_sum (fun p _=>mul_le_mul_of_nonneg_left (hCarry p) (abs_nonneg _))
      _≤_:=by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hRow i c) hV
  unfold defectEnergy
  rw [abs_div,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
  apply (div_le_iff₀ (by norm_num:0<(2:ℝ))).2
  calc
    _≤∑ i:Fin 2,|∑ c:Fin 3,carry X.eval (q,i,c)*((defectMatrix X.eval)*ᵥcarry X.eval) (q,i,c)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ i:Fin 2,∑ c:Fin 3,V*(Bdef*V):=by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro c _
      rw [abs_mul]
      exact mul_le_mul (hCarry _) (hcoord i c) (abs_nonneg _) hV
    _=_:=by simp [Finset.sum_const,nsmul_eq_mul]; ring

omit [DecidableEq F] in
theorem actualOwnerLossPartition (Ac Aff:Finset C)(δ V E Bdef LossAff:ℝ)
    (hAff:Aff⊆Ac)(hcd:0≤X.cdc)(htc:0≤X.tc)(hV:0≤V)
    (hCarry:∀ q:CC C,|carry X.eval q|≤V)
    (hSmall:∀ q∈Ac\Aff,∀ i:Fin 2,∀ c:Fin 3,
      |(X.eval.Mᵀ *ᵥ eAll X.eval) (q,i,c)-X.eval.coarse (q,i,c)|≤E)
    (hDef:∀ q∈Ac\Aff,∀ i:Fin 2,∀ c:Fin 3,
      ∑ p:CC C,|defectMatrix X.eval (q,i,c) p|≤Bdef)
    (hNoLarge:∀ q∈Ac\Aff,chord (X.coarseGroup q)≤δ)
    (hAffLoss:(∑ q∈Aff,(coarseLoss X δ q+|mismatchEnergy X.eval q|+|defectEnergy X.eval q|))≤LossAff):
    lossOwner X Ac δ≤LossAff+(X.cdc*X.tc^4/8+6*V*E+3*V^2*Bdef)*((Ac\Aff).card:ℝ):=by
  classical
  let f:C→ℝ:=fun q=>coarseLoss X δ q+|mismatchEnergy X.eval q|+|defectEnergy X.eval q|
  have hUn:(∑ q∈Ac\Aff,f q)≤(X.cdc*X.tc^4/8+6*V*E+3*V^2*Bdef)*((Ac\Aff).card:ℝ):=by
    calc
      _≤∑ q∈Ac\Aff,(X.cdc*X.tc^4/8+6*V*E+3*V^2*Bdef):=by
        apply Finset.sum_le_sum
        intro q hq
        exact add_le_add (add_le_add (unaffectedCoarseLoss X δ hcd htc q (hNoLarge q hq))
          (unaffectedMismatchEnergy X.eval V E hV hCarry q (hSmall q hq)))
          (actualDefectLocalEnergy X V Bdef hV hCarry q (hDef q hq))
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul,mul_comm]; ring
  have he:lossOwner X Ac δ=(∑ q∈Aff,f q)+(∑ q∈Ac\Aff,f q):=by
    unfold lossOwner
    have hh:=Finset.sum_sdiff hAff (f:=f)
    linarith only [hh]
  rw [he]
  exact add_le_add hAffLoss hUn

end
end XuGap.ActualOwnerLossPartition851
#print axioms XuGap.ActualOwnerLossPartition851.unaffectedCoarseLoss
#print axioms XuGap.ActualOwnerLossPartition851.actualDefectLocalEnergy
#print axioms XuGap.ActualOwnerLossPartition851.actualOwnerLossPartition
