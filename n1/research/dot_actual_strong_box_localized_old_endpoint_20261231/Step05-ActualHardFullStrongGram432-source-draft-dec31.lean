import ActualHardTwoPositiveRowsSymbol432
import Mathlib.Tactic

/-! Literal actual hard2 full doubled-form Gram receiver. All
premises concern the actual one-/double-Bianchi and contour roots,
not independently supplied hard M,N. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualHardNRowSplitGram432 (c:ActualHardRowConstants)(p:HistMomentum):
    (actualHardN c p)ᴴ*actualHardN c p=
      (1-actualHardPj c p)ᴴ*(1-actualHardPj c p)+
      (actualHardNbottom c p)ᴴ*actualHardNbottom c p:=by
  ext i j
  simp [actualHardN,Matrix.mul_apply,Matrix.add_apply,Matrix.conjTranspose_apply,
    Fintype.sum_sum_type]

theorem actualHardJointMetricGram432 (c:ActualHardRowConstants)(p:HistMomentum)
    (hH:((actualRegularHsymbol actualHardTwoPoleSplit p)⁻¹).IsHermitian)
    (hIH:(actualRegularHsymbol actualHardTwoPoleSplit p)⁻¹*
      actualRegularHsymbol actualHardTwoPoleSplit p=1)
    (hDf:(hardFineDnext 2 (-p))ᵀ=(hardFineDnext 2 p)ᴴ)
    (hD:histDnextStar 2 p=(histDnext 2 p)ᴴ)
    (hAdj:(actualHardLprime p)ᴴ*actualHardLprime p=
      actualRegularHsymbol actualHardTwoPoleSplit p+
        (histDnext 2 p)ᴴ*actualHardB p*histDnext 2 p)
    (hMix:hardFineDnext 2 p*actualHardLprime p=actualHardBh p*histDnext 2 p)
    (hBd:(actualHardBh (-p))ᵀ=(actualHardBh p)ᴴ):
    (actualHardT p)ᴴ*actualHardFineHinv c p*actualHardT p+
      (actualRegularHsymbol actualHardTwoPoleSplit p)⁻¹*(histDnext 2 p)ᴴ*
        actualHardLambda c p*histDnext 2 p*
          (actualRegularHsymbol actualHardTwoPoleSplit p)⁻¹=
      actualModifiedHinv actualHardTwoPoleSplit c.σhard p:=by
  let H:=actualRegularHsymbol actualHardTwoPoleSplit p
  let Hi:=H⁻¹
  let Lp:=actualHardLprime p
  let D:=histDnext 2 p
  let Df:=hardFineDnext 2 p
  let B:=actualHardB p
  let Bh:=actualHardBh p
  have hm:Lpᴴ*(Dfᴴ*Df)*Lp=Dᴴ*(Bhᴴ*Bh)*D:=by
    calc
      _=(Df*Lp)ᴴ*(Df*Lp):=by rw [Matrix.conjTranspose_mul];noncomm_ring
      _=_:=by rw [hMix,Matrix.conjTranspose_mul];noncomm_ring
  unfold actualHardT actualHardFineHinv actualHardLambda actualModifiedHinv
  rw [hDf,hD,hBd,Matrix.conjTranspose_mul,hH]
  change Hi*Lpᴴ*(1+(c.σfine:ℂ)•(Dfᴴ*Df))* (Lp*Hi)+
      Hi*Dᴴ*((c.σhard:ℂ)•1-B-(c.σfine:ℂ)•(Bhᴴ*Bh))*D*Hi=
      Hi+(c.σhard:ℂ)•(Hi*Dᴴ*D*Hi)
  calc
    _=Hi*(Lpᴴ*Lp+(c.σfine:ℂ)•(Lpᴴ*(Dfᴴ*Df)*Lp)+
        Dᴴ*((c.σhard:ℂ)•1-B-(c.σfine:ℂ)•(Bhᴴ*Bh))*D)*Hi:=by
      simp only [Matrix.smul_mul,Matrix.mul_smul];noncomm_ring
    _=Hi*(H+(c.σhard:ℂ)•(Dᴴ*D))*Hi:=by
      rw [hAdj,hm]
      simp only [Matrix.smul_mul,Matrix.mul_smul];noncomm_ring
    _=_:=by
      rw [Matrix.mul_add,Matrix.add_mul,hIH,Matrix.one_mul]
      simp only [Matrix.smul_mul,Matrix.mul_smul]
      noncomm_ring

theorem actualHardStrongGram432 (c:ActualHardRowConstants)(p:HistMomentum)
    (hKf:(actualHardFineHinv c p).IsHermitian)
    (hKh:(actualModifiedHinv actualHardTwoPoleSplit c.σhard p).IsHermitian)
    (hHi:((actualRegularHsymbol actualHardTwoPoleSplit p)⁻¹).IsHermitian)
    (hJf:actualHardFineHinv c p*((actualHardFineJ c p)ᴴ*actualHardFineJ c p)=1)
    (hJh:actualModifiedHinv actualHardTwoPoleSplit c.σhard p*((actualHardJ c p)ᴴ*actualHardJ c p)=1)
    (hJd:(actualHardJ c (-p))ᵀ=(actualHardJ c p)ᴴ)
    (hRoot:let R:=actualPositiveContourRoot c.lambdaRoot.lower c.lambdaRoot.upper
      (actualHardLambda c) p
      Rᴴ*R=actualHardLambda c p)
    (hMetric:(actualHardT p)ᴴ*actualHardFineHinv c p*actualHardT p+
      (actualRegularHsymbol actualHardTwoPoleSplit p)⁻¹*(histDnext 2 p)ᴴ*
        actualHardLambda c p*histDnext 2 p*
          (actualRegularHsymbol actualHardTwoPoleSplit p)⁻¹=
      actualModifiedHinv actualHardTwoPoleSplit c.σhard p):
    (actualHardM c p)ᴴ*actualHardM c p+(actualHardN c p)ᴴ*actualHardN c p=1:=by
  let J:=actualHardJ c p
  let Jf:=actualHardFineJ c p
  let Kf:=actualHardFineHinv c p
  let K:=actualModifiedHinv actualHardTwoPoleSplit c.σhard p
  let Hi:=(actualRegularHsymbol actualHardTwoPoleSplit p)⁻¹
  let P:=J*K*Jᴴ
  let T:=actualHardT p
  let D:=histDnext 2 p
  let R:=actualPositiveContourRoot c.lambdaRoot.lower c.lambdaRoot.upper
    (actualHardLambda c) p
  have hPP:P*P=P:=by
    calc
      _=J*(K*(Jᴴ*J))*K*Jᴴ:=by unfold P;noncomm_ring
      _=_:=by rw [hJh,Matrix.one_mul];rfl
  have hPH:Pᴴ=P:=by
    unfold P
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hKh]
    noncomm_ring
  have hP:actualHardPj c p=P:=by unfold actualHardPj P;rw [hJd]
  have htop:(1-actualHardPj c p)ᴴ*(1-actualHardPj c p)=1-P:=by
    rw [hP,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hPH]
    calc
      _=1-P-P+P*P:=by noncomm_ring
      _=_:=by rw [hPP];abel
  have hm:(actualHardM c p)ᴴ*actualHardM c p=J*(Tᴴ*Kf*T)*Jᴴ:=by
    unfold actualHardM
    rw [hJd]
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hKf]
    change (J*Tᴴ*Kf*Jfᴴ)*(Jf*Kf*T*Jᴴ)=_
    calc
      _=J*Tᴴ*(Kf*(Jfᴴ*Jf))*Kf*T*Jᴴ:=by noncomm_ring
      _=_:=by rw [hJf,Matrix.one_mul];noncomm_ring
  have hb:(actualHardNbottom c p)ᴴ*actualHardNbottom c p=
      J*(Hi*Dᴴ*actualHardLambda c p*D*Hi)*Jᴴ:=by
    unfold actualHardNbottom
    rw [hJd]
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hHi]
    change (J*Hi*Dᴴ*Rᴴ)*(R*D*Hi*Jᴴ)=_
    calc
      _=J*(Hi*Dᴴ*(Rᴴ*R)*D*Hi)*Jᴴ:=by noncomm_ring
      _=_:=by rw [hRoot]
  rw [actualHardNRowSplitGram432,htop,hm,hb]
  calc
    _=J*(Tᴴ*Kf*T+Hi*Dᴴ*actualHardLambda c p*D*Hi)*Jᴴ+(1-P):=by
      rw [Matrix.mul_add,Matrix.add_mul];abel
    _=1:=by rw [hMetric];change P+(1-P)=1;abel

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardJointMetricGram432
#print axioms Step17Source.Occupied.HardTwo.actualHardStrongGram432
