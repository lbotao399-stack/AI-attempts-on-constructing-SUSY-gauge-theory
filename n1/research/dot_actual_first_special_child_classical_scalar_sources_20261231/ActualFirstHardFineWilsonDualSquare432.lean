import ActualFirstHardSoftDualCurrentRead432
import ActualOrdinaryPhysicalQuotientCurl432

/-! Exact transverse square for the actual raw fine Wilson six-face
symbol with the true hard-two physical cell factor 16. This pays
the hard Legendre current energy; no longitudinal positive penalty
or physical mass gap is added. Source-only native candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualHardFineDelta432 (k:HistMomentum):ℝ:=
  ∑i:Fin 4,Complex.normSq (histQ k i)

def actualHardFineTransverse432 (k:HistMomentum)(a:Fin 4→ℂ):Fin 4→ℂ:=
  let c:=(∑i:Fin 4,star (histQ k i)*a i)/(actualHardFineDelta432 k:ℂ)
  fun i=>a i-histQ k i*c

theorem actualHardFineDeltaCast432 (k:HistMomentum):
    (∑i:Fin 4,star (histQ k i)*histQ k i)=(actualHardFineDelta432 k:ℂ):=by
  unfold actualHardFineDelta432
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm,Complex.mul_conj]

theorem actualHardFineTransverseZero432 (k:HistMomentum)(a:Fin 4→ℂ)
    (hd:0<actualHardFineDelta432 k):
    (∑i:Fin 4,star (histQ k i)*actualHardFineTransverse432 k a i)=0:=by
  let c:=(∑i:Fin 4,star (histQ k i)*a i)/(actualHardFineDelta432 k:ℂ)
  have hd0:(actualHardFineDelta432 k:ℂ)≠0:=by exact_mod_cast hd.ne'
  change (∑i,star (histQ k i)*(a i-histQ k i*c))=0
  simp_rw [mul_sub,Finset.sum_sub_distrib,←mul_assoc,←Finset.sum_mul]
  rw [actualHardFineDeltaCast432]
  unfold c
  field_simp [hd0] <;> ring

theorem actualHardFineCurlProjection432 (k:HistMomentum)(a:Fin 4→ℂ):
    actualOrdinaryAliasCurlNormSq432 k (actualHardFineTransverse432 k a)=
      actualOrdinaryAliasCurlNormSq432 k a:=by
  unfold actualOrdinaryAliasCurlNormSq432
  apply Finset.sum_congr rfl
  intro f _
  congr 1
  rw [actualHistD1FaceRead432,actualHistD1FaceRead432]
  unfold actualHardFineTransverse432
  ring

theorem actualHardFineTransverseCurlNorm432 (k:HistMomentum)(a:Fin 4→ℂ)
    (hd:0<actualHardFineDelta432 k):
    actualOrdinaryAliasCurlNormSq432 k a=
      actualHardFineDelta432 k*
        actualOrdinaryAliasPotentialNormSq432 (actualHardFineTransverse432 k a):=by
  rw [←actualHardFineCurlProjection432 k a,actualOrdinarySixFaceLagrange432,
    actualHardFineTransverseZero432 k a hd,Complex.normSq_zero,sub_zero]
  rfl

theorem actualHardFineTransversePair432 (k:HistMomentum)(a j:Fin 4→ℂ)
    (hj:∑i:Fin 4,star (histQ k i)*j i=0):
    (∑i:Fin 4,star (j i)*actualHardFineTransverse432 k a i)=
      ∑i:Fin 4,star (j i)*a i:=by
  have hj':(∑i:Fin 4,star (j i)*histQ k i)=0:=by
    have hh:=congrArg star hj
    simpa only [map_sum,star_mul,star_star,star_zero] using hh
  unfold actualHardFineTransverse432
  simp_rw [mul_sub,Finset.sum_sub_distrib,←mul_assoc,←Finset.sum_mul]
  rw [hj',zero_mul,sub_zero]

private theorem actualHardFineSquareOne432 (d:ℝ)(hd:0<d)(x j:ℂ):
    8*d*Complex.normSq (x-j*((1/(16*d):ℝ):ℂ))=
      8*d*Complex.normSq x-(star j*x).re+Complex.normSq j/(32*d):=by
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  field_simp [hd.ne'] <;> ring

/-- Exact Legendre-square identity on the literal raw six-face
Wilson curvature, per actual MID cell. The physical energy has
coefficient 8=16/2, and its dual coefficient 1/(32Δ). -/
theorem actualHardFineWilsonDualSquare432 (k:HistMomentum)(a j:Fin 4→ℂ)
    (hd:0<actualHardFineDelta432 k)
    (hj:∑i:Fin 4,star (histQ k i)*j i=0):
    let d:=actualHardFineDelta432 k
    let v:=actualHardFineTransverse432 k a
    8*d*(∑i:Fin 4,Complex.normSq (v i-j i*((1/(16*d):ℝ):ℂ)))=
      8*actualOrdinaryAliasCurlNormSq432 k a-
      (∑i:Fin 4,star (j i)*a i).re+
      (1/(32*d))*actualOrdinaryAliasPotentialNormSq432 j:=by
  dsimp only
  let d:=actualHardFineDelta432 k
  let v:=actualHardFineTransverse432 k a
  rw [actualHardFineTransverseCurlNorm432 k a hd,
    ←actualHardFineTransversePair432 k a j hj]
  unfold actualOrdinaryAliasPotentialNormSq432
  rw [Finset.mul_sum,Complex.re_sum,mul_assoc,Finset.mul_sum,←Finset.sum_sub_distrib,
    Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [actualHardFineSquareOne432 d hd]
  ring

theorem actualHardFineWilsonDualUpper432 (k:HistMomentum)(a j:Fin 4→ℂ)
    (hd:0<actualHardFineDelta432 k)
    (hj:∑i:Fin 4,star (histQ k i)*j i=0):
    (∑i:Fin 4,star (j i)*a i).re-
      8*actualOrdinaryAliasCurlNormSq432 k a≤
      (1/(32*actualHardFineDelta432 k))*actualOrdinaryAliasPotentialNormSq432 j:=by
  have he:=actualHardFineWilsonDualSquare432 k a j hd hj
  dsimp only at he
  have hn:0≤8*actualHardFineDelta432 k*
      (∑i:Fin 4,Complex.normSq (actualHardFineTransverse432 k a i-
        j i*((1/(16*actualHardFineDelta432 k):ℝ):ℂ))):=
    mul_nonneg (mul_nonneg (by norm_num) hd.le)
      (Finset.sum_nonneg (fun i _=>Complex.normSq_nonneg _))
  linarith

/-- The physical transverse optimizer attains the exact upper;
there is no positive gauge-zero-direction cost. -/
theorem actualHardFineWilsonDualAttains432 (k:HistMomentum)(j:Fin 4→ℂ)
    (hd:0<actualHardFineDelta432 k)
    (hj:∑i:Fin 4,star (histQ k i)*j i=0):
    let a:=fun i=>j i*((1/(16*actualHardFineDelta432 k):ℝ):ℂ)
    (∑i:Fin 4,star (j i)*a i).re-
      8*actualOrdinaryAliasCurlNormSq432 k a=
      (1/(32*actualHardFineDelta432 k))*actualOrdinaryAliasPotentialNormSq432 j:=by
  dsimp only
  let a:=fun i:Fin 4=>j i*((1/(16*actualHardFineDelta432 k):ℝ):ℂ)
  have ha:(∑i:Fin 4,star (histQ k i)*a i)=0:=by
    unfold a
    simp_rw [←mul_assoc,←Finset.sum_mul,hj,zero_mul]
  have hv:actualHardFineTransverse432 k a=a:=by
    funext i
    simp [actualHardFineTransverse432,ha]
  have h:=actualHardFineWilsonDualSquare432 k a j hd hj
  dsimp only at h
  rw [hv] at h
  simp [a,Complex.normSq_zero] at h
  linarith

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualHardFineWilsonDualUpper432
#print axioms Step17Source.Occupied.Marked.actualHardFineWilsonDualAttains432
