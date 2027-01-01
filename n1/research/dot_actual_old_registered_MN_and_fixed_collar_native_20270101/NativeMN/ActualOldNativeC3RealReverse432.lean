import ActualHistoryC3HermitianReal432
import ActualHistoryModifiedReality432
import ActualPositiveContourReality432

/-! Ordinary conjugate reversal of the literal complete C3, including
signed monomial average and actual exterior complement. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

theorem actualOldNativeCohomologicalRealReverse432(r:ℕ)(σ:HistSignedCoord)(p:HistMomentum)
    (hp:∀i,(p i).im=0):
    histCohomologicalAction r σ (-p)=(histCohomologicalAction r σ p).map star:=by
  ext I J
  unfold histCohomologicalAction
  simp only [Matrix.map_apply]
  split
  · exact (actualHistFacePhaseRealReverse432 σ p hp J.val).symm
  · simp

theorem actualOldNativeHermitianRealSymReverse432 {I:Type}[Fintype I]
    (B:HistMomentum→Matrix I I ℂ)(p:HistMomentum)(hp:∀i,(p i).im=0):
    histHermitianSym (histOrdinaryRealSym B) (-p)=(histHermitianSym (histOrdinaryRealSym B) p).map star:=by
  have hn:∀i,((-p) i).im=0:=by intro i;simp [hp i]
  have hr:=actualHistRealSymReverse432 B p hp
  have hr':=actualHistRealSymReverse432 B (-p) hn
  rw [neg_neg] at hr'
  ext i j
  unfold histHermitianSym
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.transpose_apply,Matrix.map_apply,smul_eq_mul,
    star_mul',star_add,star_div₀,star_ofNat,star_one,neg_neg]
  rw [←congrArg (fun A:Matrix I I ℂ=>A i j) hr',←congrArg (fun A:Matrix I I ℂ=>A j i) hr]
  rfl

theorem actualOldNativeC3RealReverse432(F:HistMomentum→Matrix HistTwo HistTwo ℂ)(γ:ℝ)
    (p:HistMomentum)(hp:∀i,(p i).im=0):
    actualC3FromDefect F γ (-p)=(actualC3FromDefect F γ p).map star:=by
  let H:=histHermitianSym (histOrdinaryRealSym (histDoubleBianchiLift F))
  let A:=fun σ q=>histCohomologicalAction 3 σ q
  let Z:=fun σ q=>(A σ q)⁻¹*H (histSignedMomentum σ q)*A σ q
  have hn:∀i,((-p) i).im=0:=by intro i;simp [hp i]
  have hz:∀σ:HistSignedCoord,Z σ (-p)=(Z σ p).map star:=by
    intro σ
    have hS:histSignedMomentum σ (-p)= -histSignedMomentum σ p:=by
      funext i
      simp [histSignedMomentum]
    have hA: A σ (-p)=(A σ p).map star:=actualOldNativeCohomologicalRealReverse432 3 σ p hp
    have hInv:(A σ (-p))⁻¹=((A σ p)⁻¹).map star:=by
      dsimp [A]
      rw [actualHistCohomologicalInverse432,actualHistCohomologicalInverse432,neg_neg]
      ext i j
      simp only [Matrix.transpose_apply,Matrix.map_apply]
      have hh:=actualOldNativeCohomologicalRealReverse432 3 σ (-p) hn
      rw [neg_neg] at hh
      exact congrArg (fun M=>M j i) hh
    have hH:H (histSignedMomentum σ (-p))=(H (histSignedMomentum σ p)).map star:=by
      rw [hS]
      exact actualOldNativeHermitianRealSymReverse432 _ _ (actualHistSignedMomentumReal432 σ p hp)
    unfold Z
    rw [hInv,hA,hH,actualMatrixConjMul432,actualMatrixConjMul432]
  have hsum:(∑σ:HistSignedCoord,Z σ (-p))=(∑σ:HistSignedCoord,Z σ p).map star:=by
    ext i j
    simp only [Matrix.sum_apply,Matrix.map_apply,star_sum]
    apply Finset.sum_congr rfl
    intro σ _
    exact congrArg (fun M=>M i j) (hz σ)
  have hG:(histDnextStar 3 (-p)*histDnext 3 (-p))=(histDnextStar 3 p*histDnext 3 p).map star:=by
    rw [actualHistDnextConjReverse432 3 p hp,actualHistDnextStarConjReverse432 3 p hp,actualMatrixConjMul432]
  change (1/384:ℂ) • (∑σ:HistSignedCoord,Z σ (-p))+(γ:ℂ) • (histDnextStar 3 (-p)*histDnext 3 (-p))=
    ((1/384:ℂ) • (∑σ:HistSignedCoord,Z σ p)+(γ:ℂ) • (histDnextStar 3 p*histDnext 3 p)).map star
  rw [hsum,hG]
  ext i j
  simp only [Matrix.map_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,
    star_mul',star_add,star_div₀,star_one,star_ofNat]
  rw [show star (γ:ℂ)=(γ:ℂ) from Complex.conj_ofReal γ]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeC3RealReverse432
