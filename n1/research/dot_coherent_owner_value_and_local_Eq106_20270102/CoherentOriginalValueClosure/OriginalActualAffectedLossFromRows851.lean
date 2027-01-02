import OriginalActualAffectedNativeFineBound851
import OriginalActualAffectedNativeNoiseBound851
import OriginalActualOwnerLossPartition851
import OriginalActualVeryLargeSeedPrice851

/-! Exact original (10.14) affected-row loss from physical absolute
numerical sources: fine/noise transported actual M entries and actual
coarse vector and comparison Box chord. The strong input sums are
literal local owner sets. No independent affected total energy price. -/
namespace XuGap.ActualAffectedLossFromRows851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851 ActualSixPhysicalRows851
 ActualCompleteFineReserve851 ActualNativeOwnerRawReserve851 ActualAffectedNativeFineBound851
 ActualVeryLargeSeedPrice851 ActualOwnerMismatchDefectPrice851 ActualOwnerLossPartition851
open scoped Matrix BigOperators
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq C]
 {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def MfTerm (Aff:Finset C):ℝ:=∑ q∈affectedSlots Aff,∑ p:FC F,|X.M (.inl p) q| * |X.eval.fine p|
def MnTerm (Aff:Finset C):ℝ:=∑ q∈affectedSlots Aff,∑ p:BC B,|X.M (.inr p) q| * |X.eval.noise p|
def coarseAbsTerm (Aff:Finset C):ℝ:=∑ q∈affectedSlots Aff,|X.eval.coarse q|
def coarseChordTerm (Aff:Finset C):ℝ:=∑ q∈Aff,chord (X.coarseGroup q)

omit [Fintype K] [DecidableEq F] [DecidableEq C] in
theorem actualAffectedMismatchSum (Aff:Finset C)(V:ℝ)(hCarry:∀ q:CC C,|carry X.eval q|≤V):
    (∑ q∈Aff,|mismatchEnergy X.eval q|)≤V*(MfTerm X Aff+MnTerm X Aff+coarseAbsTerm X Aff):=by
  have h:=Finset.sum_le_sum (s:=Aff) (fun q _=>mismatchPointAbs X.eval V hCarry q)
  unfold MfTerm MnTerm coarseAbsTerm affectedSlots at *
  have hF : (∑ q∈Aff.product (Finset.univ : Finset (Fin 2 × Fin 3)),∑ p:FC F,|X.M (.inl p) q| * |X.eval.fine p|) =
      ∑ q∈Aff,∑ ia:Fin 2 × Fin 3,∑ p:FC F,|X.M (.inl p) (q,ia)| * |X.eval.fine p| :=
    Finset.sum_product' Aff Finset.univ (fun q ia => ∑ p:FC F,|X.M (.inl p) (q,ia)| * |X.eval.fine p|)
  have hN : (∑ q∈Aff.product (Finset.univ : Finset (Fin 2 × Fin 3)),∑ p:BC B,|X.M (.inr p) q| * |X.eval.noise p|) =
      ∑ q∈Aff,∑ ia:Fin 2 × Fin 3,∑ p:BC B,|X.M (.inr p) (q,ia)| * |X.eval.noise p| :=
    Finset.sum_product' Aff Finset.univ (fun q ia => ∑ p:BC B,|X.M (.inr p) (q,ia)| * |X.eval.noise p|)
  have hC : (∑ q∈Aff.product (Finset.univ : Finset (Fin 2 × Fin 3)),|X.eval.coarse q|) =
      ∑ q∈Aff,∑ ia:Fin 2 × Fin 3,|X.eval.coarse (q,ia)| :=
    Finset.sum_product' Aff Finset.univ (fun q ia => |X.eval.coarse (q,ia)|)
  rw [hF,hN,hC]
  simp only [Fintype.sum_prod_type]
  have he:(∑ q∈Aff,V*(∑ i:Fin 2,∑ a:Fin 3,((∑ p:InputRow F B,|X.eval.M p (q,i,a)| * |eAll X.eval p|)+|X.eval.coarse (q,i,a)|)))=
      V*((∑ q∈Aff,∑ i:Fin 2,∑ a:Fin 3,∑ p:FC F,|X.M (.inl p) (q,i,a)| * |X.eval.fine p|)+
        (∑ q∈Aff,∑ i:Fin 2,∑ a:Fin 3,∑ p:BC B,|X.M (.inr p) (q,i,a)| * |X.eval.noise p|)+
        (∑ q∈Aff,∑ i:Fin 2,∑ a:Fin 3,|X.eval.coarse (q,i,a)|)):=by
    simp only [Fintype.sum_sum_type,eAll,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib]
    rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib]
    rfl
  rw [he] at h
  simpa only [Fintype.sum_prod_type] using h

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq C] [NeZero n] in
theorem actualAffectedCoarseLossSum (Aff:Finset C)(δ:ℝ)(hcd:0≤X.cdc)(htc:0≤X.tc)(hbc:0≤X.bc):
    (∑ q∈Aff,coarseLoss X δ q)≤X.cdc*X.tc^4/8*(Aff.card:ℝ)+X.bc*X.tc*coarseChordTerm X Aff:=by
  have hp(q:C):coarseLoss X δ q≤X.cdc*X.tc^4/8+X.bc*X.tc*chord (X.coarseGroup q):=by
    have hr:0≤chord (X.coarseGroup q):=Real.sqrt_nonneg _
    have ha:0≤X.cdc*X.tc^4/8:=by positivity
    have hb:0≤X.bc*X.tc*chord (X.coarseGroup q):=by positivity
    unfold coarseLoss
    by_cases h:chord (X.coarseGroup q)≤X.tc
    · rw [if_pos h]
      have hpow:=pow_le_pow_left₀ hr h 4
      have hh:=mul_le_mul_of_nonneg_left hpow hcd
      linarith only [hh,hb]
    · rw [if_neg h]
      split <;> linarith only [ha,hb]
  refine (Finset.sum_le_sum (fun q _=>hp q)).trans ?_
  unfold coarseChordTerm
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  simp only [Finset.sum_const,nsmul_eq_mul]
  ring_nf
  exact le_refl _

/-- Exact physical affected losses with the true M_f and M_n, coarse
ell/Box price, uniform rough defect row and actual affected-anchor
count. Nonnegative Box coefficients are required explicitly. -/
theorem actualAffectedJointPrice (Af:Finset F)(Ab:Finset B)(Aff:Finset C)(δ W T Ccarry Bdef Bf Bn Bc Bbox Ff Fn Fc Fbox Nf Nn Nc Nbox CountCap:ℝ)
    (ht:0≤X.t)(hTc:0≤X.tc)(hTcFit:X.tc≤2*X.t)(hcd:0≤X.cdc)(hbc:0≤X.bc)(hCcarry:0≤Ccarry)(_hBdef:0≤Bdef)
    (hFbox:0≤Fbox)(hNbox:0≤Nbox)(hCountCap:0≤CountCap)
    (hCarry:∀ q:CC C,|carry X.eval q|≤Ccarry*X.t)
    (hDef:∀ q∈Aff,∀ i:Fin 2,∀ a:Fin 3,∑ p:CC C,|defectMatrix X.eval (q,i,a) p|≤Bdef)
    (hMf:MfTerm X Aff≤Bf*X.t*(Aff.card:ℝ)+Ff*(∑ p∈S X∩Af,chord (X.fineGroup p))+Nf*(∑ b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b)))
    (hMn:MnTerm X Aff≤Bn*X.t*(Aff.card:ℝ)+Fn*(∑ p∈S X∩Af,chord (X.fineGroup p))+Nn*(∑ b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b)))
    (hCoarse:coarseAbsTerm X Aff≤Bc*X.t*(Aff.card:ℝ)+Fc*(∑ p∈S X∩Af,chord (X.fineGroup p))+Nc*(∑ b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b)))
    (hBox:coarseChordTerm X Aff≤Bbox*X.t*(Aff.card:ℝ)+Fbox*(∑ p∈S X∩Af,chord (X.fineGroup p))+Nbox*(∑ b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b)))
    (hCount:(Aff.card:ℝ)≤CountCap*((veryFine X Af T).card+(veryNoise X Ab T).card:ℕ))
    (hBound:0≤X.cdc*X.tc^4/8+3*(Ccarry*X.t)^2*Bdef+Ccarry*X.t^2*(Bf+Bn+Bc)+X.bc*X.tc*Bbox*X.t)
    (hQuartic:X.cdc*X.tc^4/8+3*(Ccarry*X.t)^2*Bdef+Ccarry*X.t^2*(Bf+Bn+Bc)+X.bc*X.tc*Bbox*X.t≤
      X.t^2*(X.cdc+3*Ccarry^2*Bdef+Ccarry*(Bf+Bn+Bc)+2*X.bc*Bbox)):
    (∑ q∈Aff,(coarseLoss X δ q+|mismatchEnergy X.eval q|+|defectEnergy X.eval q|))≤
      (Ccarry*(Ff+Fn+Fc)+2*X.bc*Fbox)*fineLinear X Af+
      (Ccarry*(Nf+Nn+Nc)+2*X.bc*Nbox)*X.t*(∑ b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b))+
      (X.cdc+3*Ccarry^2*Bdef+Ccarry*(Bf+Bn+Bc)+2*X.bc*Bbox)*X.t^2*CountCap*((veryFine X Af T).card+(veryNoise X Ab T).card:ℕ):=by
  let SF:=∑ p∈S X∩Af,chord (X.fineGroup p)
  let SN:=∑ b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b)
  let Qc:=X.cdc*X.tc^4/8+3*(Ccarry*X.t)^2*Bdef+Ccarry*X.t^2*(Bf+Bn+Bc)+X.bc*X.tc*Bbox*X.t
  let Qmax:=X.t^2*(X.cdc+3*Ccarry^2*Bdef+Ccarry*(Bf+Bn+Bc)+2*X.bc*Bbox)
  let Mlarge:ℝ:=((veryFine X Af T).card+(veryNoise X Ab T).card:ℕ)
  have hf0:0≤SF:=Finset.sum_nonneg (fun p _=>Real.sqrt_nonneg _)
  have hn0:0≤SN:=Finset.sum_nonneg (fun b _=>Real.sqrt_nonneg _)
  change MfTerm X Aff≤Bf*X.t*(Aff.card:ℝ)+Ff*SF+Nf*SN at hMf
  change MnTerm X Aff≤Bn*X.t*(Aff.card:ℝ)+Fn*SF+Nn*SN at hMn
  change coarseAbsTerm X Aff≤Bc*X.t*(Aff.card:ℝ)+Fc*SF+Nc*SN at hCoarse
  change coarseChordTerm X Aff≤Bbox*X.t*(Aff.card:ℝ)+Fbox*SF+Nbox*SN at hBox
  have hm:=actualAffectedMismatchSum X Aff (Ccarry*X.t) hCarry
  have hm':(∑ q∈Aff,|mismatchEnergy X.eval q|)≤Ccarry*X.t*((Bf+Bn+Bc)*X.t*(Aff.card:ℝ)+(Ff+Fn+Fc)*SF+(Nf+Nn+Nc)*SN):=by
    have hM:=mul_le_mul_of_nonneg_left (add_le_add (add_le_add hMf hMn) hCoarse) (mul_nonneg hCcarry ht)
    nlinarith only [hm,hM]
  have hc:=actualAffectedCoarseLossSum X Aff δ hcd hTc hbc
  have hc':(∑ q∈Aff,coarseLoss X δ q)≤X.cdc*X.tc^4/8*(Aff.card:ℝ)+X.bc*X.tc*Bbox*X.t*(Aff.card:ℝ)+2*X.bc*Fbox*X.t*SF+2*X.bc*Nbox*X.t*SN:=by
    have hB:=mul_le_mul_of_nonneg_left hBox (mul_nonneg hbc hTc)
    have hF:=mul_le_mul_of_nonneg_right hTcFit (mul_nonneg (mul_nonneg hbc hFbox) hf0)
    have hN:=mul_le_mul_of_nonneg_right hTcFit (mul_nonneg (mul_nonneg hbc hNbox) hn0)
    nlinarith only [hc,hB,hF,hN]
  have hd:(∑ q∈Aff,|defectEnergy X.eval q|)≤3*(Ccarry*X.t)^2*Bdef*(Aff.card:ℝ):=by
    calc
      _≤∑ q∈Aff,3*(Ccarry*X.t)^2*Bdef:=Finset.sum_le_sum (fun q hq=>actualDefectLocalEnergy X (Ccarry*X.t) Bdef (mul_nonneg hCcarry ht) hCarry q (hDef q hq))
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul,mul_comm]
  have hcount':(Aff.card:ℝ)≤CountCap*Mlarge:=hCount
  have hLarge:0≤CountCap*Mlarge:=mul_nonneg hCountCap (Nat.cast_nonneg _)
  have hQ:Qc≤Qmax:=hQuartic
  have hQc:0≤Qc:=hBound
  have hsmall:Qc*(Aff.card:ℝ)≤Qmax*(CountCap*Mlarge):=
    (mul_le_mul_of_nonneg_left hcount' hQc).trans (mul_le_mul_of_nonneg_right hQ hLarge)
  simp only [Finset.sum_add_distrib]
  change _≤(Ccarry*(Ff+Fn+Fc)+2*X.bc*Fbox)*(X.t*SF)+(Ccarry*(Nf+Nn+Nc)+2*X.bc*Nbox)*X.t*SN+(X.cdc+3*Ccarry^2*Bdef+Ccarry*(Bf+Bn+Bc)+2*X.bc*Bbox)*X.t^2*CountCap*Mlarge
  dsimp [Qc,Qmax] at hsmall
  nlinarith only [hm',hc',hd,hsmall]

end
end XuGap.ActualAffectedLossFromRows851
#print axioms XuGap.ActualAffectedLossFromRows851.actualAffectedMismatchSum
#print axioms XuGap.ActualAffectedLossFromRows851.actualAffectedCoarseLossSum
#print axioms XuGap.ActualAffectedLossFromRows851.actualAffectedJointPrice
