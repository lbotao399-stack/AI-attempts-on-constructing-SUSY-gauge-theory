import ActualPortCenteredContactExpand432
import ActualPortTargetGrassParity432
/-! The fitted centered mass is real, not necessarily nonnegative.
An auxiliary square root may be imaginary. Only even auxiliary degree
survives the exact fixed Gaussian, so each surviving split coefficient
is real when a and b² are real. No arbitrary square-root phase. -/
namespace Paper
open YM YM.CF YM.CF.Lat Matrix
noncomputable section
set_option maxHeartbeats 700000
variable {n:Type*}[Fintype n][LinearOrder n]

theorem actualPortGrassWordParity432(l:List n):
    actualPortGrassParity432 (actualPortGrassWord432 l)=
      (-1:ℂ)^l.length • actualPortGrassWord432 l:=by
  induction l with
  | nil=>simp [actualPortGrassWord432]
  | cons i l ih=>
    change actualPortGrassParity432 (actualPortGrassGen432 i*actualPortGrassWord432 l)=
      (-1:ℂ)^(l.length+1) • (actualPortGrassGen432 i*actualPortGrassWord432 l)
    rw [map_mul,actualPortGrassParityGen432,ih,pow_succ]
    simp [mul_smul_comm,neg_mul,smul_neg,neg_smul]

theorem actualPortAuxOddWordZero432(hn:Even (Fintype.card n))(C:Op n)(l:List n)
    (hl:Odd l.length):
    actualPortBerezinLight432 (actualPortGrassGaussian432 C*actualPortGrassWord432 l)=0:=by
  apply actualPortOddGaussianFibreZero432 hn
  rw [actualPortGrassWordParity432,hl.neg_one_pow,neg_one_smul]

theorem actualPortEvenAuxPowerReal432(b:ℂ)(hb:star (b*b)=b*b)(k:ℕ)(hk:Even k):
    star (b^k)=b^k:=by
  obtain ⟨q,rfl⟩:=hk
  have h:b^(q+q)=(b*b)^q:=by rw [←two_mul,pow_mul,pow_two]
  rw [h,star_pow,hb]

theorem actualPortCenteredSplitCoeff432(a b:ℂ)(l:List n)(t:ActualPortCenteredSplitTerm432 n)
    (ht:t∈actualPortCenteredSplitExpand432 a b l):
    ∃z:ℂ,star z=z ∧ t.c=z*a^t.l.length*b^t.r.length:=by
  induction l generalizing t with
  | nil=>
    simp only [actualPortCenteredSplitExpand432,List.mem_singleton] at ht
    subst t
    exact ⟨1,by simp,by simp⟩
  | cons i l ih=>
    simp only [actualPortCenteredSplitExpand432,List.mem_append,List.mem_map] at ht
    rcases ht with ⟨r,hr,rfl⟩|⟨r,hr,rfl⟩
    · obtain ⟨z,hz,hc⟩:=ih r hr
      refine ⟨z,hz,?_⟩
      simp [actualPortCenteredSplitL432,hc,pow_succ] <;> ring
    · obtain ⟨z,hz,hc⟩:=ih r hr
      refine ⟨z*(-1:ℂ)^r.l.length,by simp [hz],?_⟩
      simp [actualPortCenteredSplitR432,hc,pow_succ] <;> ring

theorem actualPortCenteredSurvivingCoeffReal432(a b:ℂ)(ha:star a=a)(hb:star (b*b)=b*b)
    (l:List n)(t:ActualPortCenteredSplitTerm432 n)(ht:t∈actualPortCenteredSplitExpand432 a b l)
    (hr:Even t.r.length): star t.c=t.c:=by
  obtain ⟨z,hz,hc⟩:=actualPortCenteredSplitCoeff432 a b l t ht
  have haP:star (a^t.l.length)=a^t.l.length:=by rw [star_pow,ha]
  have hbP:=actualPortEvenAuxPowerReal432 b hb t.r.length hr
  rw [hc,star_mul,star_mul,hbP,haP,hz]
  ring

end
end Paper
#print axioms Paper.actualPortGrassWordParity432
#print axioms Paper.actualPortAuxOddWordZero432
#print axioms Paper.actualPortEvenAuxPowerReal432
#print axioms Paper.actualPortCenteredSplitCoeff432
#print axioms Paper.actualPortCenteredSurvivingCoeffReal432
