import Step05ActualHardOneBianchiMatrixFactor432
import ActualHistoryC3SymmetricFactor432

/-! Literal rectangular hard one-Bianchi ordinary-real and signed
averages preserve the actual Delta factorization. True covariance
of actual Delta supplied by hard relative range/E2 argument. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators Matrix

theorem actualHardRectRealFactor432
    (F:HistMomentum→Matrix HistThree HistTwo ℂ)
    (Δ:HistMomentum→Matrix HistTwo HistTwo ℂ)(p:HistMomentum)
    (h:histDnextStar 2 p*F p+(F(-p))ᵀ*histDnext 2 p=Δ p)
    (hR:histDnextStar 2 (fun i=>-star (p i))*F (fun i=>-star (p i))+
      (F (-(fun i=>-star (p i))))ᵀ*histDnext 2 (fun i=>-star (p i))=
        Δ (fun i=>-star (p i)))
    (hΔ:(Δ (fun i=>-star (p i))).map star=Δ p):
    histDnextStar 2 p*histRectOrdinaryRealSym F p+
      (histRectOrdinaryRealSym F (-p))ᵀ*histDnext 2 p=Δ p:=by
  have hmap:=congrArg (fun M:Matrix HistTwo HistTwo ℂ=>M.map star) hR
  simp only [Matrix.map_add,Matrix.map_mul (starRingEnd ℂ),actualHistDnextStarReal432,
    actualHistDnextReal432,←Matrix.transpose_map,hΔ] at hmap
  have hneg: (-(fun i=>-star (p i)):HistMomentum)=(fun i=>-star ((-p) i)):=by
    funext i;simp
  rw [hneg] at hmap
  unfold histRectOrdinaryRealSym
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.transpose_smul,Matrix.transpose_add]
  calc
    _=(1/2:ℂ)•((histDnextStar 2 p*F p+(F(-p))ᵀ*histDnext 2 p)+
      (histDnextStar 2 p*(F (fun i=>-star (p i))).map star+
        ((F (fun i=>-star ((-p) i))).map star)ᵀ*histDnext 2 p)):=by
      simp only [smul_add];abel
    _=_:=by rw [h,hmap];simp [←two_smul ℂ]

theorem actualHardRectSignedFactor432
    (F:HistMomentum→Matrix HistThree HistTwo ℂ)
    (Δ:HistMomentum→Matrix HistTwo HistTwo ℂ)(p:HistMomentum)
    (hF:∀σ:HistSignedCoord,
      histDnextStar 2 (histSignedMomentum σ p)*F (histSignedMomentum σ p)+
        (F (-(histSignedMomentum σ p)))ᵀ*histDnext 2 (histSignedMomentum σ p)=Δ (histSignedMomentum σ p))
    (hCov:∀σ:HistSignedCoord,
      (histCohomologicalAction 2 σ p)⁻¹*Δ (histSignedMomentum σ p)*
        histCohomologicalAction 2 σ p=Δ p):
    histDnextStar 2 p*histRectSignedAverage 3 2 F p+
      (histRectSignedAverage 3 2 F (-p))ᵀ*histDnext 2 p=Δ p:=by
  let A:=fun r σ=>histCohomologicalAction r σ p
  let q:=fun σ=>histSignedMomentum σ p
  have hTrans (σ:HistSignedCoord):
      ((histCohomologicalAction 3 σ (-p))⁻¹*
        F (histSignedMomentum σ (-p))*histCohomologicalAction 2 σ (-p))ᵀ=
      (A 2 σ)⁻¹*(F (-(q σ)))ᵀ*A 3 σ:=by
    simp only [Matrix.transpose_mul,actualHistSignedMomentumNeg432,q,A,
      actualHistCohomologicalInverse432,neg_neg,Matrix.transpose_transpose]
    noncomm_ring
  have hOne (σ:HistSignedCoord):
      histDnextStar 2 p*((A 3 σ)⁻¹*F (q σ)*A 2 σ)+
        ((A 2 σ)⁻¹*(F (-(q σ)))ᵀ*A 3 σ)*histDnext 2 p=Δ p:=by
    calc
      _=(histDnextStar 2 p*(A 3 σ)⁻¹)*F (q σ)*A 2 σ+
        (A 2 σ)⁻¹*(F (-(q σ)))ᵀ*(A 3 σ*histDnext 2 p):=by noncomm_ring
      _=((A 2 σ)⁻¹*histDnextStar 2 (q σ))*F (q σ)*A 2 σ+
        (A 2 σ)⁻¹*(F (-(q σ)))ᵀ*(histDnext 2 (q σ)*A 2 σ):=by
        rw [show histDnextStar 2 p*(A 3 σ)⁻¹=
          (A 2 σ)⁻¹*histDnextStar 2 (q σ) from
          (actualHistDnextStarSignedCovariance432 2 σ p).symm,
          show A 3 σ*histDnext 2 p=histDnext 2 (q σ)*A 2 σ from
          (actualHistDnextSignedCovariance432 2 σ p).symm]
      _=(A 2 σ)⁻¹*(histDnextStar 2 (q σ)*F (q σ)+
        (F (-(q σ)))ᵀ*histDnext 2 (q σ))*A 2 σ:=by noncomm_ring
      _=_:=by rw [hF σ,hCov σ]
  unfold histRectSignedAverage
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.transpose_smul,Matrix.transpose_sum]
  simp_rw [hTrans]
  rw [←smul_add,←Finset.sum_add_distrib]
  change (1/384:ℂ)•(∑σ:HistSignedCoord,
    histDnextStar 2 p*((A 3 σ)⁻¹*F (q σ)*A 2 σ)+
      ((A 2 σ)⁻¹*(F (-(q σ)))ᵀ*A 3 σ)*histDnext 2 p)=Δ p
  simp_rw [hOne]
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card HistSignedCoord=384 by decide,nsmul_eq_mul]
  ext I J
  simp [Matrix.smul_apply]
  ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardRectRealFactor432
#print axioms Step17Source.Occupied.HardTwo.actualHardRectSignedFactor432
