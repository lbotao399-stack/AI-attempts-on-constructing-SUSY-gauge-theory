import ActualHistoryC3LiteralFactor432
import ActualModifiedHistoryMetricRealPositive432

/-! On genuine real momenta the literal two symmetry averages
produce a Hermitian matrix; the actual signed action is unitary,
and the gamma term is Hermitian. No complex-momentum Hermiticity. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

theorem actualHistRealNegStar432 (p:HistMomentum)(hp:∀i,(p i).im=0):
    (fun i=>-star (p i))= -p:=by
  funext i
  have h:star (p i)=p i:=by
    apply Complex.ext
    · simp
    · simp [hp i]
  simp [h]

theorem actualHistRealSymReverse432 {I:Type}[Fintype I]
    (B:HistMomentum→Matrix I I ℂ)(p:HistMomentum)(hp:∀i,(p i).im=0):
    (histOrdinaryRealSym B (-p)).map star=histOrdinaryRealSym B p:=by
  have hn:∀i,((-p) i).im=0:=by intro i; simp [hp i]
  unfold histOrdinaryRealSym
  rw [actualHistRealNegStar432 p hp,actualHistRealNegStar432 (-p) hn,neg_neg]
  ext I J
  simp only [Matrix.map_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,star_mul,star_add,star_div₀,star_ofNat,star_one]
  simp only [star_star]
  ring

theorem actualHistHermitianRealSym432 {I:Type}[Fintype I]
    (B:HistMomentum→Matrix I I ℂ)(p:HistMomentum)(hp:∀i,(p i).im=0):
    (histHermitianSym (histOrdinaryRealSym B) p).IsHermitian:=by
  have hn:∀i,((-p) i).im=0:=by intro i; simp [hp i]
  have hr:=actualHistRealSymReverse432 B p hp
  have hr' :=actualHistRealSymReverse432 B (-p) hn
  rw [neg_neg] at hr'
  rw [Matrix.IsHermitian]
  ext i j
  unfold histHermitianSym
  simp only [Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.transpose_apply,
    smul_eq_mul,star_mul,star_add,star_div₀,star_ofNat,star_one]
  change (star (histOrdinaryRealSym B p j i)+star (histOrdinaryRealSym B (-p) i j))*(1/2:ℂ)=_
  have he:=congrArg (fun A:Matrix I I ℂ=>A i j) hr
  have he':=congrArg (fun A:Matrix I I ℂ=>A j i) hr'
  change star (histOrdinaryRealSym B (-p) i j)=_ at he
  change star (histOrdinaryRealSym B p j i)=_ at he'
  rw [he,he']
  ring

theorem actualHistFacePhaseRealReverse432 (σ:HistSignedCoord)(p:HistMomentum)
    (hp:∀i,(p i).im=0)(I:Finset (Fin 4)):
    star (histFaceSignedPhase σ p I)=histFaceSignedPhase σ (-p) I:=by
  rw [actualHistFacePhaseFactor432,actualHistFacePhaseFactor432]
  simp only [star_mul,star_intCast,star_prod]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro a ha
  have hP:star (p a)=p a:=by apply Complex.ext <;> simp [hp a]
  unfold actualHistAxisPhase432 histAxisSign
  by_cases h:σ.2 a
  · simp [h,Complex.star_def,←Complex.exp_conj,Complex.conj_I,Pi.neg_apply,
      show (starRingEnd ℂ) (p a)=p a from hP, mul_comm]
  · simp [h]

theorem actualHistSignedActionUnitary432 (r:ℕ)(σ:HistSignedCoord)(p:HistMomentum)
    (hp:∀i,(p i).im=0):
    (histCohomologicalAction r σ p)⁻¹=(histCohomologicalAction r σ p)ᴴ:=by
  rw [actualHistCohomologicalInverse432]
  ext I J
  unfold histCohomologicalAction
  simp only [Matrix.transpose_apply,Matrix.conjTranspose_apply]
  split
  · exact (actualHistFacePhaseRealReverse432 σ p hp I.val).symm
  · simp

theorem actualHistSignedMomentumReal432 (σ:HistSignedCoord)(p:HistMomentum)
    (hp:∀i,(p i).im=0):∀i,(histSignedMomentum σ p i).im=0:=by
  intro i
  unfold histSignedMomentum histAxisSign
  split <;> simp [hp]

theorem actualHistC3HermitianReal432
    (F:HistMomentum→Matrix HistTwo HistTwo ℂ)(γ:ℝ)(p:HistMomentum)
    (hp:∀i,(p i).im=0):
    (actualC3FromDefect F γ p).IsHermitian:=by
  unfold actualC3FromDefect histSignedSymmetricAverage
  apply Matrix.IsHermitian.add
  · have hsum : (∑σ:HistSignedCoord,
      (histCohomologicalAction 3 σ p)⁻¹*
        histHermitianSym (histOrdinaryRealSym (histDoubleBianchiLift F)) (histSignedMomentum σ p)*
        histCohomologicalAction 3 σ p).IsHermitian:=by
      rw [Matrix.IsHermitian,Matrix.conjTranspose_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [actualHistSignedActionUnitary432 3 σ p hp]
      exact Matrix.isHermitian_conjTranspose_mul_mul _
        (actualHistHermitianRealSym432 (histDoubleBianchiLift F) _
          (actualHistSignedMomentumReal432 σ p hp))
    apply hsum.smul
    unfold IsSelfAdjoint
    norm_num
  · have h : (histDnextStar 3 p*histDnext 3 p).IsHermitian:=by
      rw [actualHistDnextRealStar432 3 p hp]
      exact Matrix.isHermitian_conjTranspose_mul_self _
    apply h.smul
    unfold IsSelfAdjoint
    simp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistC3HermitianReal432
