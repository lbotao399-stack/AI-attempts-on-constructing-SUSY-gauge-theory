import ActualHistoryExteriorSignedSharp432
import ActualHistoryExteriorD3D2432
import ActualHistoryModifiedReality432
import Mathlib.Data.Fintype.Perm

/-! Exact algebraic factorization of the literal native C3 three
averages and gamma completion. The input covariance/reality
receipts concern the actual Fstar (supplied separately by corrected
physical history, not a chosen B). Source-only. -/
set_option maxRecDepth 2048
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
open Set

theorem actualHistDnextReal432 (r:ℕ)(p:HistMomentum):
    (histDnext r (fun i=>-star (p i))).map star=histDnext r p:=by
  ext I J
  simp only [Matrix.map_apply,histDnext]
  change (starRingEnd ℂ) (∑ a∈I.val, if I.val.erase a=J.val then (-1:ℂ)^((I.val.filter (fun b=>b<a)).card)*histQ (fun i=>-star (p i)) a else 0) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h:I.val.erase a=J.val
  · simp [h,histQ,←Complex.exp_conj,Complex.conj_I,Complex.star_def, mul_comm, mul_left_comm, mul_assoc]
  · simp [h]

theorem actualHistDnextStarReal432 (r:ℕ)(p:HistMomentum):
    (histDnextStar r (fun i=>-star (p i))).map star=histDnextStar r p:=by
  unfold histDnextStar
  rw [show (-(fun i=>-star (p i)):HistMomentum)=(fun i=>-star ((-p) i)) by
      funext i; simp]
  rw [Matrix.transpose_map,actualHistDnextReal432]

/-- Actual signed average preserves the factorization when the
actual source F is covariant under the same signed cochain action. -/
theorem actualHistSignedAverageFactor432
    (F:HistMomentum→Matrix (HistFace 2) (HistFace 2) ℂ)
    (B:HistMomentum→Matrix (HistFace 3) (HistFace 3) ℂ)
    (D:Set HistMomentum)(p:HistMomentum)(hp:p∈D)
    (hD:∀σ:HistSignedCoord,histSignedMomentum σ p∈D)
    (hB:∀q∈D,histDnextStar 2 q*B q*histDnext 2 q=F q)
    (hCov:∀σ:HistSignedCoord,
      (histCohomologicalAction 2 σ p)⁻¹*F (histSignedMomentum σ p)*
        histCohomologicalAction 2 σ p=F p):
    histDnextStar 2 p*histSignedSymmetricAverage 3 B p*histDnext 2 p=F p:=by
  unfold histSignedSymmetricAverage
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  have h (σ:HistSignedCoord):
      histDnextStar 2 p*((histCohomologicalAction 3 σ p)⁻¹*
        B (histSignedMomentum σ p)*histCohomologicalAction 3 σ p)*histDnext 2 p=F p:=by
    calc
      _=(histDnextStar 2 p*(histCohomologicalAction 3 σ p)⁻¹)*
        B (histSignedMomentum σ p)*(histCohomologicalAction 3 σ p*histDnext 2 p):=by simp only [Matrix.mul_assoc]
      _=((histCohomologicalAction 2 σ p)⁻¹*histDnextStar 2 (histSignedMomentum σ p))*
        B (histSignedMomentum σ p)*(histDnext 2 (histSignedMomentum σ p)*
          histCohomologicalAction 2 σ p):=by
        rw [actualHistDnextStarSignedCovariance432,actualHistDnextSignedCovariance432]
      _=(histCohomologicalAction 2 σ p)⁻¹*(histDnextStar 2 (histSignedMomentum σ p)*
        B (histSignedMomentum σ p)*histDnext 2 (histSignedMomentum σ p))*
          histCohomologicalAction 2 σ p:=by simp only [Matrix.mul_assoc]
      _=F p:=by rw [hB _ (hD σ),hCov]
  simp_rw [h]
  have hcard:Fintype.card HistSignedCoord=384:=by norm_num [HistSignedCoord,Fintype.card_perm]
  rw [Finset.sum_const,Finset.card_univ,hcard,←Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  norm_num

/-- True gamma completion has zero two-form pullback. -/
theorem actualHistGammaThreeFactorZero432 (p:HistMomentum)(γ:ℝ):
    histDnextStar 2 p*((γ:ℂ) • (histDnextStar 3 p*histDnext 3 p))*histDnext 2 p=0:=by
  rw [Matrix.mul_smul,Matrix.smul_mul]
  have h:histDnextStar 2 p*(histDnextStar 3 p*histDnext 3 p)*histDnext 2 p=
      (histDnextStar 2 p*histDnextStar 3 p)*(histDnext 3 p*histDnext 2 p):=by simp only [Matrix.mul_assoc]
  rw [h,actualHistD3D2Zero432,Matrix.mul_zero,smul_zero]

/-- Real and analytic-transpose averages, exact actual source reality
and sharp symmetry. -/
theorem actualHistOrdinaryRealSymFactor432
    (F:HistMomentum→Matrix (HistFace 2) (HistFace 2) ℂ)
    (B:HistMomentum→Matrix (HistFace 3) (HistFace 3) ℂ)
    (p:HistMomentum)
    (h:histDnextStar 2 p*B p*histDnext 2 p=F p)
    (h':histDnextStar 2 (fun i=>-star (p i))*B (fun i=>-star (p i))*
      histDnext 2 (fun i=>-star (p i))=F (fun i=>-star (p i)))
    (hF:(F (fun i=>-star (p i))).map star=F p):
    histDnextStar 2 p*histOrdinaryRealSym B p*histDnext 2 p=F p:=by
  have he:=congrArg (fun M:Matrix (HistFace 2) (HistFace 2) ℂ=>M.map star) h'
  simp only [actualMatrixConjMul432,actualHistDnextReal432,
    actualHistDnextStarReal432,hF] at he
  unfold histOrdinaryRealSym
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,h,he]
  ext I J
  simp [Matrix.smul_apply,Matrix.add_apply]
  ring

theorem actualHistHermitianSymFactor432
    (F:HistMomentum→Matrix (HistFace 2) (HistFace 2) ℂ)
    (B:HistMomentum→Matrix (HistFace 3) (HistFace 3) ℂ)
    (p:HistMomentum)
    (h:histDnextStar 2 p*B p*histDnext 2 p=F p)
    (h':histDnextStar 2 (-p)*B (-p)*histDnext 2 (-p)=F (-p))
    (hF:(F (-p))ᵀ=F p):
    histDnextStar 2 p*histHermitianSym B p*histDnext 2 p=F p:=by
  have he:=congrArg Matrix.transpose h'
  simp only [Matrix.transpose_mul,histDnextStar,neg_neg,Matrix.transpose_transpose,hF] at he
  unfold histHermitianSym
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,h]
  have he':histDnextStar 2 p*(B (-p))ᵀ*histDnext 2 p=F p:=by
    rw [Matrix.mul_assoc]
    exact he
  rw [he']
  ext I J
  simp [Matrix.smul_apply,Matrix.add_apply]
  ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistSignedAverageFactor432
#print axioms Step17Source.Occupied.HardTwo.actualHistGammaThreeFactorZero432
