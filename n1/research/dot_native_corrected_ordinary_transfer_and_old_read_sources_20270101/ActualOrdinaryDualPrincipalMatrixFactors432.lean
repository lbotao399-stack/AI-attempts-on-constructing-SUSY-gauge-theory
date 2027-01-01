import ActualOrdinaryCorrectedHDeltaPair432
import ActualOrdinaryDualAliasExteriorFilter432

/-! Literal matrix rebinds for corrected principal T, actual finite
sorted two-face types and actual diagonal meromorphic G. Every
nonzero factor is a physical principal factor on the admitted patch.
Source candidate, not native replay. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

def actualHistGmerDiag432 (S:ActualDiagonalPoleSplit)(p:HistMomentum):
    Matrix (Fin 4) (Fin 4) ℂ:=Matrix.diagonal (S.Gmer p)

def actualHistGhatDiag432 (S:ActualDiagonalPoleSplit)(p:HistMomentum):
    Matrix (Fin 4) (Fin 4) ℂ:=Matrix.diagonal (S.Ghat p)

theorem actualHistGmerDiagEq432 (S:ActualDiagonalPoleSplit)(p:HistMomentum):
    actualHistGmerDiag432 S p=(S.s p)⁻¹ • actualHistGhatDiag432 S p:=by
  ext i j
  by_cases h:i=j
  · subst j
    simp [actualHistGmerDiag432,actualHistGhatDiag432,ActualDiagonalPoleSplit.Gmer,
      Matrix.diagonal_apply,Matrix.smul_apply,div_eq_mul_inv,mul_comm]
  · simp [actualHistGmerDiag432,actualHistGhatDiag432,Matrix.diagonal_apply,h]

/-- Exact principal one-step physical covariance with a true
R_step (including one actual current noise) and not cumulative rem. -/
theorem actualOrdinaryPrincipalFilterCovariance432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hκ:step.κ≠0)(hs:S.s (histScale step.L p)≠0):
    let O:=actualOrdinaryPoleStep S step
    let k:=histScale step.L p
    (1/(step.L:ℂ)^4) • (histF1Diag step k*actualHistGmerDiag432 S k*
      histF1Diag step (-k)) = actualHistGmerDiag432 O p-
        Matrix.diagonal (histOneStepRemainder S step p):=by
  dsimp only
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  ext i j
  by_cases h:i=j
  · subst j
    have hg:=histOneStepGhatIdentity S step p i hκ
    change (actualOrdinaryPoleStep S step).Ghat p i=
      histOneStepNumerator S step p i+((step.L:ℂ)^2*S.s (histScale step.L p))*
        histOneStepRemainder S step p i at hg
    simp only [histF1Diag,actualHistGmerDiag432,Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,
      ActualDiagonalPoleSplit.Gmer,hg]
    change _=(histOneStepNumerator S step p i+
      ((step.L:ℂ)^2*S.s (histScale step.L p))*histOneStepRemainder S step p i)/
      ((step.L:ℂ)^2*S.s (histScale step.L p))-_ 
    unfold histOneStepNumerator histFilterStar
    field_simp [hL,hs] <;> ring
  · simp [histF1Diag,actualHistGmerDiag432,Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply,h]

private theorem actualHistFaceSortedPairLocal432 (I:HistFace 2):
    ∃i j:Fin 4,i<j ∧ I.val={i,j}:=by
  obtain ⟨i,j,hij,hI⟩:=Finset.card_eq_two.mp I.property
  rcases lt_or_gt_of_ne hij with h|h
  · exact ⟨i,j,h,hI⟩
  · exact ⟨j,i,h,hI.trans (by ext k; simp [or_comm])⟩

/-- Corrected matrix principal Hdelta identity (the old H' prefactor
would make this theorem false). -/
theorem actualOrdinaryPrincipalMetricDifferenceMatrix432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hκ:step.κ≠0)
    (hhin:actualRegularHscalar S (histScale step.L p)≠0)
    (hhout:actualRegularHscalar (actualOrdinaryPoleStep S step) p≠0)
    (hg:∀i,S.Ghat (histScale step.L p) i≠0)
    (hgo:∀i,(actualOrdinaryPoleStep S step).Ghat p i≠0):
    let k:=histScale step.L p
    let O:=actualOrdinaryPoleStep S step
    O.s p • actualHDelta S step p = actualRegularHsymbol S k-
      (actualY0Regular S step p/(step.L:ℂ)^4) •
        (histF2Diag step k*histF2Diag step (-k)*actualRegularHsymbol O p):=by
  dsimp only
  ext I J
  by_cases h:I=J
  · subst J
    obtain ⟨i,j,hij,hI⟩:=actualHistFaceSortedPairLocal432 I
    simpa only [actualHDelta,actualRegularHsymbol,histF2Diag,Matrix.diagonal_mul_diagonal,
      Matrix.smul_apply,Matrix.sub_apply,Matrix.diagonal_apply_eq,smul_eq_mul,mul_assoc] using
      actualPrincipalMetricDifference432 S step p I i j hij hI hκ hhin hhout
        (hg i) (hg j) (hgo i) (hgo j)
  · simp [actualHDelta,actualRegularHsymbol,histF2Diag,Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply,h]

theorem actualOrdinaryPrincipalF2Inverse432 (step:ActualOrdinaryHistoryStep)
    (k:HistMomentum)(hF:∀I,histF2Entry step k I≠0):
    histF2InvDiag step k*histF2Diag step k=1:=by
  ext I J
  by_cases h:I=J
  · subst J
    simp [histF2InvDiag,histF2Diag,Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply,Matrix.one_apply,hF I]
  · simp [histF2InvDiag,histF2Diag,Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply,Matrix.one_apply,h]

/-- Diagonal filter cancellation in the same order as the literal
principal T expression; no arbitrary matrix commutativity. -/
theorem actualOrdinaryPrincipalF2MetricCancel432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(p k:HistMomentum)
    (hF:∀I,histF2Entry step k I≠0):
    (histF2Diag step k*histF2Diag step (-k)*actualRegularHsymbol S p)*
      histF2InvDiag step k=histF2Diag step (-k)*actualRegularHsymbol S p:=by
  ext I J
  by_cases h:I=J
  · subst J
    simp only [histF2InvDiag,histF2Diag,actualRegularHsymbol,Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq]
    field_simp [hF I]
  · simp [histF2InvDiag,histF2Diag,actualRegularHsymbol,Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply,h]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryPrincipalFilterCovariance432
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryPrincipalMetricDifferenceMatrix432
