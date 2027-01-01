import ActualOrdinaryC3DefectRange432
import ActualHistoryC3EntryBilinearBound432

/-! Pay the original sigma schedule in PSD form. The analytic
fine-relative cap and original unmodified cap are retained as
actual quantitative receipts; choosing sigma before L leaves at
least one unit coarse margin. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators ComplexOrder

theorem actualOrdinaryC3FineBudget432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum)(c b:ℝ)(hp:∀i,(p i).im=0)
    (hH:((actualRegularHsymbol (actualOrdinaryPoleStep S step) p)⁻¹).IsHermitian)
    (hσ:0≤row.σfine)
    (hbudget:c+row.σfine*b+1≤row.σout)
    (hFine:((b:ℂ) • actualOrdinaryCoarseComplementGram432 S step p-
      actualOrdinaryFineComplementGram432 S step p).PosSemidef):
    (((row.σout-c-1:ℝ):ℂ) • actualOrdinaryCoarseComplementGram432 S step p-
      (row.σfine:ℂ) • actualOrdinaryFineComplementGram432 S step p).PosSemidef:=by
  let A:=actualOrdinaryCoarseComplement432 S step p
  let G:=actualOrdinaryCoarseComplementGram432 S step p
  let F:=actualOrdinaryFineComplementGram432 S step p
  have hG:G.PosSemidef:=by
    change (actualOrdinaryCoarseComplementGram432 S step p).PosSemidef
    rw [actualOrdinaryCoarseGramHermitian432 S step p hp hH]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hR:0≤row.σout-c-1-row.σfine*b:=by linarith
  have hP:=hG.smul (by exact_mod_cast hR : (0:ℂ)≤((row.σout-c-1-row.σfine*b:ℝ):ℂ))
  have hQ:=hFine.smul (by exact_mod_cast hσ : (0:ℂ)≤(row.σfine:ℂ))
  have h:=hP.add hQ
  convert h using 1
  ext i j
  simp [G,F,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem actualHistResponseGramEntry432 {I:Type}[Fintype I]
    (R:Matrix I I ℂ)(C:ℝ)(hc:0≤C)(hR:∀i j,‖R i j‖≤C):
    ∀i j,‖(Rᴴ*R) i j‖≤(Fintype.card I:ℝ)*C^2:=by
  intro i j
  rw [Matrix.mul_apply]
  calc
    _≤∑k:I,‖Rᴴ i k*R k j‖:=norm_sum_le _ _
    _≤∑k:I,C^2:=by
      apply Finset.sum_le_sum
      intro k _
      simp only [Matrix.conjTranspose_apply,norm_mul,norm_star,pow_two]
      exact mul_le_mul (hR k i) (hR k j) (norm_nonneg _) hc
    _=_:=by simp [nsmul_eq_mul]

theorem actualHistResponseBudgetPSD432 {I:Type}[Fintype I][DecidableEq I]
    (R:Matrix I I ℂ)(C m:ℝ)(hc:0≤C)(hm:0≤m)(hR:∀i j,‖R i j‖≤C)
    (hBudget:m*(Fintype.card I:ℝ)^2*C^2≤1):
    ((1:Matrix I I ℂ)-(m:ℂ) • (Rᴴ*R)).PosSemidef:=by
  let B:=Rᴴ*R
  let K:ℝ:=(Fintype.card I:ℝ)*C^2
  have hB:B.IsHermitian:=Matrix.isHermitian_conjTranspose_mul_self R
  have hK:0≤K:=by dsimp [K];positivity
  have hcap:∀i j,‖B i j‖≤K:=actualHistResponseGramEntry432 R C hc hR
  have hHerm:((1:Matrix I I ℂ)-(m:ℂ) • B).IsHermitian:=
    Matrix.isHermitian_one.sub (hB.smul (by unfold IsSelfAdjoint; simp))
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm
  intro z
  rw [Complex.nonneg_iff]
  constructor
  · have h:=actualHistVecBilinearEntryCap432 B K hK hcap z z
    have hz:=actualHistVecNormSqNonneg432 z
    rw [mul_assoc,Real.mul_self_sqrt hz] at h
    have hRe:actualHistVecQuad432 B z≤(Fintype.card I:ℝ)*K*actualHistVecNormSq432 z:=by
      unfold actualHistVecQuad432
      exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans h)
    have h1:m*actualHistVecQuad432 B z≤m*((Fintype.card I:ℝ)*K*actualHistVecNormSq432 z):=
      mul_le_mul_of_nonneg_left hRe hm
    have h2:m*((Fintype.card I:ℝ)*K*actualHistVecNormSq432 z)≤actualHistVecNormSq432 z:=by
      have hh:m*(Fintype.card I:ℝ)*K≤1:=by dsimp [K];nlinarith
      calc
        _=(m*(Fintype.card I:ℝ)*K)*actualHistVecNormSq432 z:=by ring
        _≤1*actualHistVecNormSq432 z:=mul_le_mul_of_nonneg_right hh hz
        _=_:=one_mul _
    simp only [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have hs:=congrArg Complex.re (actualHistVecPairSelf432 z)
    change (star z ⬝ᵥ z).re=_ at hs
    rw [hs]
    change 0≤actualHistVecNormSq432 z-m*actualHistVecQuad432 B z
    linarith [h1.trans h2]
  · symm
    exact hHerm.im_star_dotProduct_mulVec_self z

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryC3FineBudget432
#print axioms Step17Source.Occupied.HardTwo.actualHistResponseBudgetPSD432
