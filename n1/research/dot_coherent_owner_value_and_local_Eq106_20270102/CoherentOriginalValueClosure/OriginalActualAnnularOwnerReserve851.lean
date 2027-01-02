import OriginalActualAnnularAffineReserve851
import OriginalActualNativeOwnerRawReserve851
import OriginalActualOwnerLossPartition851

/-! Original Corollary10.4 actual physical annulus on one owner. True
retained fine/noise row squares minus their actual selected affine
squares, true weak coarse quartic, actual local mismatch and defect,
and positive complement. No independent annular total energy premise. -/
namespace XuGap.ActualAnnularOwnerReserve851
open ActualPhysicalRowPriceBinding851 ActualPhysicalRowPointwisePrice851 ActualNativeCurvatureChord851
 ActualSixPhysicalRows851 ActualAnnularAffineReserve851 ActualNativeOwnerRawReserve851
 ActualNativeCoarseReserve851 ActualUnaffectedMismatch851 ActualOwnerLossPartition851 ActualOwnerMismatchDefectPrice851
open scoped BigOperators Matrix
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq C]
 {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def fineAffineSub (Af:Finset F)(aff:F→Fin 2→Fin 3→ℝ)(sel:F→Bool):ℝ:=
  ∑ p∈Af,if sel p then (∑ i:Fin 2,∑ c:Fin 3,(aff p i c)^2)/2 else 0

def noiseAffineSub (Ab:Finset B)(aff:B→Fin 3→ℝ)(sel:B→Bool):ℝ:=
  ∑ b∈Ab,if sel b then (∑ c:Fin 3,(aff b c)^2)/2 else 0

omit [DecidableEq F] in
theorem actualAnnularOwnerReserve (Af:Finset F)(Ab:Finset B)(Ac:Finset C)(Ak:Finset K)
    (affF:F→Fin 2→Fin 3→ℝ)(affB:B→Fin 3→ℝ)(selF:F→Bool)(selB:B→Bool)
    (A E V Dm Dg:ℝ)(hcd:0≤X.cd)(hκ:0≤X.κ)(hcdc:0≤X.cdc)(hA:0≤A)(hE:0≤E)(hV:0≤V)
    (hFine:∀ p∈Af,chord (X.fineGroup p)≤X.t ∧ X.eval.mask p=true)
    (hFT:∀ p∈Af,∀ i c,|trueFineResidual X p i c|≤A)
    (hFA:∀ p∈Af,∀ i c,|affF p i c|≤A)
    (hFE:∀ p∈Af,∀ i c,|trueFineResidual X p i c-affF p i c|≤E)
    (hBT:∀ b∈Ab,∀ c,|trueNoiseResidual X b c|≤A)
    (hBA:∀ b∈Ab,∀ c,|affB b c|≤A)
    (hBE:∀ b∈Ab,∀ c,|trueNoiseResidual X b c-affB b c|≤E)
    (hCoarse:∀ q∈Ac,chord (X.coarseGroup q)≤X.tc)
    (hCarry:∀ q:CC C,|carry X.eval q|≤V)
    (hMismatch:∀ q∈Ac,∀ i:Fin 2,∀ a:Fin 3,|(X.eval.Mᵀ *ᵥ eAll X.eval) (q,i,a)-X.eval.coarse (q,i,a)|≤Dm)
    (hDefect:∀ q∈Ac,∀ i:Fin 2,∀ a:Fin 3,∑ p:CC C,|defectMatrix X.eval (q,i,a) p|≤Dg):
    -(6*A*E*(Af.card:ℝ)+3*A*E*(Ab.card:ℝ)+(X.cdc*X.tc^4/8+6*V*Dm+3*V^2*Dg)*(Ac.card:ℝ))≤
      rawOwner X Af Ab Ac Ak-fineAffineSub Af affF selF-noiseAffineSub Ab affB selB:=by
  have hf:(∑ p∈Af,-(6*A*E))≤∑ p∈Af,(fineEnergy X.eval p-(if selF p then (∑ i:Fin 2,∑ c:Fin 3,(affF p i c)^2)/2 else 0)):=
    Finset.sum_le_sum (fun p hp=>actualAnnularFineAffine X p (affF p) (selF p) A E hcd (hFine p hp).1 (hFine p hp).2 hA hE (hFT p hp) (hFA p hp) (hFE p hp))
  have hb:(∑ b∈Ab,-(3*A*E))≤∑ b∈Ab,(noiseEnergy X.eval b-(if selB b then (∑ c:Fin 3,(affB b c)^2)/2 else 0)):=
    Finset.sum_le_sum (fun b hb=>actualAnnularNoiseAffine X b (affB b) (selB b) A E hκ hA hE (hBT b hb) (hBA b hb) (hBE b hb))
  have hc:(∑ q∈Ac,-(X.cdc*X.tc^4/8))≤∑ q∈Ac,coarseEnergy X.eval q:=by
    apply Finset.sum_le_sum
    intro q hq
    rw [evalCoarseRow X q hcdc,physicalCoarseSmall (X.coarseGroup q) (Real.sqrt X.cdc) X.bc X.tc (hCoarse q hq),Real.sq_sqrt hcdc]
    have hp:chord (X.coarseGroup q)^4≤X.tc^4:=pow_le_pow_left₀ (Real.sqrt_nonneg _) (hCoarse q hq) 4
    have hh:=mul_le_mul_of_nonneg_left hp hcdc
    linarith only [hh]
  have hm:(∑ q∈Ac,-(6*V*Dm))≤∑ q∈Ac,mismatchEnergy X.eval q:=by
    exact Finset.sum_le_sum (fun q hq=>(neg_le_neg (unaffectedMismatchEnergy X.eval V Dm hV hCarry q (hMismatch q hq))).trans (neg_abs_le _))
  have hd:(∑ q∈Ac,-(3*V^2*Dg))≤∑ q∈Ac,defectEnergy X.eval q:=by
    exact Finset.sum_le_sum (fun q hq=>(neg_le_neg (actualDefectLocalEnergy X V Dg hV hCarry q (hDefect q hq))).trans (neg_abs_le _))
  have hk:0≤∑ k∈Ak,complementEnergy X.eval k:=Finset.sum_nonneg (fun k _=>actualComplementNonnegative X.eval k)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at hf hb hc hm hd
  unfold rawOwner fineAffineSub noiseAffineSub
  linarith only [hf,hb,hc,hm,hd,hk]

end
end XuGap.ActualAnnularOwnerReserve851
#print axioms XuGap.ActualAnnularOwnerReserve851.actualAnnularOwnerReserve
