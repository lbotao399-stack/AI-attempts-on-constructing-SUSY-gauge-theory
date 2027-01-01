import Step05ActualNativeA0StationaryVectorPair432
import ActualDiagonalHistoryRealPositiveSplit432

/-! Unexpanded original fine and centered-noise bilinear pair
per actual alias fiber, identical to the physical Fourier row
read after finite DFT. κ and L⁴ occur exactly once. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

theorem rawTopNativeHistQConj432(p:HistMomentum)(hp:∀i,(p i).im=0)(i:Fin 4):
    star (histQ p i)=histQstar p i:=
  (actualHistQStarReal432 p hp i).symm

theorem rawTopNativeA0AliasPairExpanded432(S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(hp:∀i,(p i).im=0)
    (hk:∀l:HistAlias step.L,∀i,(histAliasMomentum step.L p l i).im=0)
    (hκ:step.κ≠0)(h:ActualA0PhysicalStationary432 S step p)
    (b:Fin 4→ℂ)(v:HistAlias step.L→Fin 4→ℂ)(χ:ℂ):
    (step.L:ℂ)^4*(∑l:HistAlias step.L,∑i:Fin 4,
      star (v l i)*(∑r:Fin 4,actualHistCurvatureK432 S (histAliasMomentum step.L p l) i r*
        actualA0AliasVector432 S step p b l r))+
    (step.κ:ℂ)*(∑i:Fin 4,
      star ((∑l:HistAlias step.L,histFilter step.L step.J (histAliasMomentum step.L p l) i*v l i)
        -histQ p i*χ)*actualA0CoarseResidual432 S step p b i)=0:=by
  let k:=histAliasMomentum step.L p
  let R:=actualA0CoarseResidual432 S step p b
  let K:=fun l i=>∑r:Fin 4,actualHistCurvatureK432 S (k l) i r*
        actualA0AliasVector432 S step p b l r
  let F:=fun l i=>histFilterStar step.L step.J (k l) i
  have hn(i:Fin 4):star ((∑l:HistAlias step.L,histFilter step.L step.J (k l) i*v l i)-histQ p i*χ)*R i=
      (∑l:HistAlias step.L,star (v l i)*F l i*R i)-star χ*(histQstar p i*R i):=by
    simp only [star_sub,star_sum,star_mul,sub_mul,Finset.sum_mul,rawTopNativeHistQConj432 p hp]
    have hFk(l:HistAlias step.L):star (histFilter step.L step.J (k l) i)=F l i:=
      (actualHistFilterConj432 step.L step.J (k l) (hk l) i).symm
    simp_rw [hFk]
    change (∑l:HistAlias step.L,star (v l i)*F l i*R i)-star χ*histQstar p i*R i=_
    ring
  change (step.L:ℂ)^4*(∑l:HistAlias step.L,∑i:Fin 4,star (v l i)*K l i)+
    (step.κ:ℂ)*∑i:Fin 4,star ((∑l:HistAlias step.L,histFilter step.L step.J (k l) i*v l i)-histQ p i*χ)*R i=0
  simp_rw [hn,Finset.sum_sub_distrib,mul_sub,←Finset.mul_sum (a:=star χ)]
  rw [Finset.sum_comm (s:=(Finset.univ:Finset (Fin 4))) (t:=(Finset.univ:Finset (HistAlias step.L)))]
  have hFine:(step.L:ℂ)^4*(∑l:HistAlias step.L,∑i:Fin 4,star (v l i)*K l i)+
      (step.κ:ℂ)*(∑l:HistAlias step.L,∑i:Fin 4,star (v l i)*F l i*R i)=0:=by
    simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro l _
    apply Finset.sum_eq_zero
    intro i _
    have hs:=actualA0FineVectorStationary432 S step p hκ h b l i
    change (step.L:ℂ)^4*K l i+(step.κ:ℂ)*F l i*R i=0 at hs
    linear_combination star (v l i)*hs
  have hCoarse:(step.κ:ℂ)*(∑i:Fin 4,histQstar p i*R i)=0:=actualA0CoarseFrameStationary432 S step p h b
  calc
    _=(step.L:ℂ)^4*(∑l:HistAlias step.L,∑i:Fin 4,star (v l i)*K l i)+(step.κ:ℂ)*(∑l:HistAlias step.L,∑i:Fin 4,star (v l i)*F l i*R i)-star χ*((step.κ:ℂ)*(∑i:Fin 4,histQstar p i*R i)):=by ring
    _=0:=by rw [hCoarse,mul_zero,sub_zero,hFine]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.rawTopNativeA0AliasPairExpanded432
