import ActualOldOrdinaryVariableBandGraphParameters432
import ActualOldOrdinaryCenteredBoxReflection432
import ActualHistoryCompactBoxCore432
import Mathlib.Analysis.RCLike.Sqrt
/-! Same actual original variable spin history at real momenta.
Conjugation of literal centered box is opposite q; odd centered
evenness implies real filter. Literal Wilson K, Ω, sin and same
finite alias graph are real without assuming a pole inverse at 0.
Then Hden=D(1+v.v) gives |Hden|≥D on punctured real region.
No complex-strip conjugation or alternate graph used. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex XuGap.OriginalOccupiedBandBilinearPole851
open scoped BigOperators ComplexOrder ComplexConjugate
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryHistBoxReal432(L:ℕ)(hodd:L%2=1)(q:HistMomentum)
    (hq:∀i,conj (q i)=q i):conj (histBox L q)=histBox L q:=by
  calc
    conj (histBox L q)=histBox L (-q):=by
      unfold histBox
      rw [map_prod]
      apply Finset.prod_congr rfl;intro i _
      rw [map_div₀,map_natCast,map_sum]
      congr 1
      apply Finset.sum_congr rfl;intro j _
      rw [←Complex.exp_conj]
      congr 1
      simp only [map_mul,map_sub,map_natCast,Complex.conj_I,map_neg,hq,Pi.neg_apply]
      ring
    _=histBox L q:=actualOldOrdinaryCenteredBoxEven432 L hodd q

theorem actualOldOrdinarySpinFilterReal432(steps:List ActualOrdinaryHistoryStep)
    (hodd:∀s∈steps,s.L%2=1)(q:HistMomentum)(hq:∀i,conj (q i)=q i):
    conj (actualOldOrdinarySpinFilterLiteral432 steps q)=actualOldOrdinarySpinFilterLiteral432 steps q:=by
  induction steps with
  | nil=>simp [actualOldOrdinarySpinFilterLiteral432]
  | cons s tail ih=>
    have hq':∀i:Fin 4,conj ((actualOldOrdinarySpinWidthLiteral432 tail:ℂ)*q i)=
        (actualOldOrdinarySpinWidthLiteral432 tail:ℂ)*q i:=by intro i;simp [hq]
    rw [actualOldOrdinarySpinFilterLiteral432,map_mul,map_pow,
      actualOldOrdinaryHistBoxReal432 s.L (hodd s (List.mem_cons_self ..)) _ hq',
      ih (fun t ht=>hodd t (List.mem_cons_of_mem s ht))]

theorem actualOldOrdinaryAliasMomentumReal432(L:ℕ)(p:HistMomentum)(l:HistAlias L)
    (hp:∀i,conj (p i)=p i)(i:Fin 4):
    conj (histAliasMomentum L p l i)=histAliasMomentum L p l i:=by
  unfold histAliasMomentum
  simp [hp,map_ofNat]

theorem actualOldOrdinaryWilsonKRealConj432(q:HistMomentum)(hq:∀i,conj (q i)=q i):
    conj (actualOldOrdinaryBandKLiteral432 q)=actualOldOrdinaryBandKLiteral432 q:=by
  unfold actualOldOrdinaryBandKLiteral432
  simp [←Complex.cos_conj,hq,map_ofNat]

theorem actualOldOrdinaryWilsonOmegaRealConj432(q:HistMomentum)(hq:∀i,conj (q i)=q i):
    conj (actualOldOrdinaryBandOmegaLiteral432 q)=actualOldOrdinaryBandOmegaLiteral432 q:=by
  let k:=actualOldOrdinaryBandKLiteral432 q
  have hk:((k.re:ℝ):ℂ)=k:=(Complex.conj_eq_iff_re.mp (actualOldOrdinaryWilsonKRealConj432 q hq))
  have hs(i:Fin 4):(((Complex.sin (q i)).re:ℝ):ℂ)=Complex.sin (q i):=by
    apply Complex.conj_eq_iff_re.mp
    rw [←Complex.sin_conj,hq]
  have he:k^2+∑i:Fin 4,Complex.sin (q i)^2=
      (((k.re)^2+∑i:Fin 4,(Complex.sin (q i)).re^2:ℝ):ℂ):=by
    push_cast
    simp_rw [hk,hs]
  have hnon:0≤(k.re)^2+∑i:Fin 4,(Complex.sin (q i)).re^2:=by positivity
  have hp:0≤(k^2+∑i:Fin 4,Complex.sin (q i)^2:ℂ):=by rw [he];exact_mod_cast hnon
  change conj (Complex.sqrt (k^2+∑i:Fin 4,Complex.sin (q i)^2))=
    Complex.sqrt (k^2+∑i:Fin 4,Complex.sin (q i)^2)
  rw [Complex.sqrt_of_nonneg hp]
  simp

theorem actualOldOrdinaryBandKernelReal432(q:HistMomentum)(hq:∀i,conj (q i)=q i)(i:Fin 4):
    conj (actualOldOrdinaryBandKernelLiteral432 i q)=actualOldOrdinaryBandKernelLiteral432 i q:=by
  unfold actualOldOrdinaryBandKernelLiteral432
  rw [map_div₀,←Complex.sin_conj,hq,map_add,actualOldOrdinaryWilsonOmegaRealConj432 q hq,
    actualOldOrdinaryWilsonKRealConj432 q hq]

theorem actualOldOrdinaryVariableGraphReal432(steps:List ActualOrdinaryHistoryStep)
    (hodd:∀s∈steps,s.L%2=1)(p:HistMomentum)(hp:∀i,conj (p i)=p i)(i:Fin 4):
    conj (actualOldOrdinarySpinGraphAlias432 steps (actualOldOrdinaryBandKernelLiteral432 i) p)=
      actualOldOrdinarySpinGraphAlias432 steps (actualOldOrdinaryBandKernelLiteral432 i) p:=by
  unfold actualOldOrdinarySpinGraphAlias432
  dsimp
  rw [map_div₀,map_sum,map_natCast]
  congr 1
  apply Finset.sum_congr rfl;intro l _
  rw [map_mul,map_pow,actualOldOrdinarySpinFilterReal432 steps hodd _
    (actualOldOrdinaryAliasMomentumReal432 _ p l hp),
    actualOldOrdinaryBandKernelReal432 _ (actualOldOrdinaryAliasMomentumReal432 _ p l hp)]

theorem actualOldOrdinaryVariableHdenRealLower432(steps:List ActualOrdinaryHistoryStep)
    (hodd:∀s∈steps,s.L%2=1)(p:HistMomentum)(hp:∀i,conj (p i)=p i)
    (hD:actualOldOrdinarySpinPrincipalDLiteral432 steps p≠0)
    (hD0:0≤(actualOldOrdinarySpinPrincipalDLiteral432 steps p).re):
    (actualOldOrdinarySpinPrincipalDLiteral432 steps p).re≤
      ‖actualOldOrdinaryVariableSpinHden432 steps p‖:=by
  let D:=actualOldOrdinarySpinPrincipalDLiteral432 steps p
  let A:=actualOldOrdinarySpinPrincipalALiteral432 steps p
  let W:=actualOldOrdinarySpinPrincipalWLiteral432 steps p
  let u:=actualOldOrdinarySpinNonprincipalLiteral432 steps p
  let d:=actualOldOrdinarySpinPrincipaldLiteral432 steps p
  let H:=actualOldOrdinaryVariableSpinHden432 steps p
  let v:=fun i=>actualOldOrdinarySpinGraphAlias432 steps (actualOldOrdinaryBandKernelLiteral432 i) p
  have hv:v=(fun i=>u i+A*d i/D):=funext fun i=>actualOldOrdinaryVariableSpinPrincipalSplit432 steps p i hD
  have hh:1+dot v v=H/D:=by
    rw [hv]
    exact originalBandDotPunctured D A W u d (actualOldOrdinaryVariableWilsonFactor432 steps p) hD
  have hHe:H=D*(1+dot v v):=by rw [hh];field_simp [show D≠0 from hD]
  have him(i:Fin 4):(v i).im=0:=Complex.conj_eq_iff_im.mp (actualOldOrdinaryVariableGraphReal432 steps hodd p hp i)
  have hdotIm:(dot v v).im=0:=by
    unfold dot
    simp [Fin.sum_univ_four,Complex.add_im,Complex.mul_im,him]
  have hdotN:0≤(dot v v).re:=by
    unfold dot
    simp only [Fin.sum_univ_four,Complex.add_re,Complex.mul_re,him,mul_zero,sub_zero]
    nlinarith [mul_self_nonneg (v 0).re,mul_self_nonneg (v 1).re,mul_self_nonneg (v 2).re,mul_self_nonneg (v 3).re]
  calc
    D.re≤H.re:=by
      rw [hHe,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,hdotIm,add_zero,mul_zero,sub_zero]
      nlinarith [mul_nonneg hD0 hdotN]
    _≤‖H‖:=Complex.re_le_norm _
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryHistBoxReal432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryVariableGraphReal432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryVariableHdenRealLower432
