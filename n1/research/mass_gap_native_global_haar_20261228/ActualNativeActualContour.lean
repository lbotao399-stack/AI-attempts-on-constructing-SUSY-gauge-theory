import XuGap.ActualNativeTorusLift
namespace XuGap.ActualNativeActualContour
noncomputable section
open Complex Set MeasureTheory
open scoped BigOperators Interval
open UnitAddTorus
open XuGap.ActualNativeTorusLift XuGap.ActualNativeTorusContour

abbrev CArgs:=Fin 4→ℂ

def complexPoint (x y:RealArgs):CArgs:=
  fun i=>(2*Real.pi*x i:ℝ)+Complex.I*(y i:ℂ)

def charWeight (n:Fin 4→ℤ) (p:CArgs):ℂ:=
  Complex.exp (-Complex.I*(∑ i:Fin 4,(n i:ℂ)*p i))

def weightedSymbol (F:CArgs→ℂ) (n:Fin 4→ℤ) (y:RealArgs) (x:RealArgs):ℂ:=
  charWeight n (complexPoint x y)*F (complexPoint x y)

theorem complexPoint_im (x y:RealArgs) (i:Fin 4):(complexPoint x y i).im=y i:=by
  simp [complexPoint,Complex.mul_im]

theorem charWeight_periodic (n m:Fin 4→ℤ) (p:CArgs):
    charWeight n (fun i=>p i+(m i:ℂ)*(2*(Real.pi:ℂ)))=charWeight n p:=by
  unfold charWeight
  have he:(∑ i:Fin 4,(n i:ℂ)*(p i+(m i:ℂ)*(2*(Real.pi:ℂ))))=
      (∑ i:Fin 4,(n i:ℂ)*p i)+((∑ i:Fin 4,n i*m i:ℤ):ℂ)*(2*(Real.pi:ℂ)):=by
    simp_rw [mul_add,←mul_assoc,Finset.sum_add_distrib]
    rw [←Finset.sum_mul]
    push_cast
    rw [←Finset.sum_mul]
  rw [he,mul_add,show -Complex.I*(((∑ i:Fin 4,n i*m i:ℤ):ℂ)*(2*(Real.pi:ℂ)))=
      ((-(∑ i:Fin 4,n i*m i:ℤ):ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) by push_cast;ring,
      Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem weightedSymbol_periodic (F:CArgs→ℂ)
    (hF:∀ (p:CArgs) (m:Fin 4→ℤ),F (fun i=>p i+(m i:ℂ)*(2*(Real.pi:ℂ)))=F p)
    (n:Fin 4→ℤ) (y:RealArgs) :
    ∀ (x:RealArgs) (m:Fin 4→ℤ),weightedSymbol F n y (fun i=>x i+(m i:ℝ))=weightedSymbol F n y x:=by
  intro x m
  unfold weightedSymbol
  have h:complexPoint (fun i=>x i+(m i:ℝ)) y=
      fun i=>complexPoint x y i+(m i:ℂ)*(2*(Real.pi:ℂ)):=by
    funext i;unfold complexPoint;push_cast;ring
  rw [h,charWeight_periodic,hF]

theorem complexPoint_continuous (y:RealArgs):Continuous (fun x:RealArgs=>complexPoint x y):=by
  apply continuous_pi
  intro i
  unfold complexPoint
  exact (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_apply i))).add continuous_const

theorem charWeight_continuous (n:Fin 4→ℤ):Continuous (charWeight n):=by
  unfold charWeight
  exact Complex.continuous_exp.comp (continuous_const.mul (continuous_finset_sum _ (fun i _=>continuous_const.mul (continuous_apply i))))

theorem weightedSymbol_continuous (F:CArgs→ℂ) (n:Fin 4→ℤ) (y:RealArgs) (a:ℝ)
    (hF:∀ p:CArgs,(∀ i,|(p i).im|<a)→DifferentiableAt ℂ F p)
    (hy:∀ i,|y i|<a):
    Continuous (weightedSymbol F n y):=by
  apply continuous_iff_continuousAt.mpr
  intro x
  unfold weightedSymbol
  have hq:∀ i,|(complexPoint x y i).im|<a:=fun i=>by rw [complexPoint_im];exact hy i
  have hc:ContinuousAt (fun w=>complexPoint w y) x:=(complexPoint_continuous y).continuousAt
  have h1:ContinuousAt (fun w=>charWeight n (complexPoint w y)) x:=ContinuousAt.comp (f:=fun w:RealArgs=>complexPoint w y) (g:=charWeight n) ((charWeight_continuous n).continuousAt) hc
  have h2:ContinuousAt (fun w=>F (complexPoint w y)) x:=ContinuousAt.comp (f:=fun w:RealArgs=>complexPoint w y) (g:=F) ((hF (complexPoint x y) hq).continuousAt) hc
  exact h1.mul h2

theorem charWeight_norm (n:Fin 4→ℤ) (p:CArgs):
    ‖charWeight n p‖=Real.exp (∑ i:Fin 4,(n i:ℝ)*(p i).im):=by
  unfold charWeight
  rw [Complex.norm_exp]
  congr 1
  rw [Complex.mul_re]
  simp only [Complex.neg_re,Complex.I_re,neg_zero,Complex.neg_im,Complex.I_im,zero_mul,
    neg_mul,one_mul,zero_sub,neg_neg,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,mul_zero,add_zero]
  rw [←Complex.imLm_coe,map_sum]
  simp [Complex.imLm_coe,Complex.mul_im]

theorem real_char_eq (n:Fin 4→ℤ) (x:RealArgs):
    charWeight n (complexPoint x 0)=mFourier (-n) (ActualNativeTorusLift.circleMap x):=by
  unfold charWeight
  change Complex.exp (-Complex.I*(∑ i:Fin 4,(n i:ℂ)*complexPoint x 0 i))=
    ∏ i:Fin 4,fourier ((-n) i) (ActualNativeTorusLift.circleMap x i)
  rw [Finset.mul_sum,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  simp only [ActualNativeTorusLift.circleMap,fourier_coe_apply,complexPoint,Pi.zero_apply,Complex.ofReal_zero,mul_zero,add_zero,Pi.neg_apply,Int.cast_neg]
  congr 1
  push_cast
  ring

def signedShift (n:Fin 4→ℤ) (b:ℝ) (j:Fin 4):ℝ:=if 0≤n j then -b else b

def partialShift (n:Fin 4→ℤ) (b:ℝ) (m:ℕ):RealArgs:=
  fun j=>if j.val < m then signedShift n b j else 0

theorem partialShift_bound (n:Fin 4→ℤ) (b:ℝ) (hb:0≤b) (m:ℕ) (i:Fin 4):
    |partialShift n b m i|≤b:=by
  unfold partialShift signedShift
  split
  · split <;> simp [abs_of_nonneg hb,hb]
  · simp [hb]

theorem partialShift_full_weight (n:Fin 4→ℤ) (b:ℝ):
    (∑ i:Fin 4,(n i:ℝ)*partialShift n b 4 i)=-b*(∑ i:Fin 4,|(n i:ℝ)|):=by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold partialShift signedShift
  rw [if_pos i.isLt]
  by_cases h:0≤n i
  · have hR:0≤(n i:ℝ):=by exact_mod_cast h
    rw [if_pos h,abs_of_nonneg hR]
    ring
  · have hR:(n i:ℝ)<0:=by exact_mod_cast (lt_of_not_ge h)
    rw [if_neg h,abs_of_neg hR]
    ring

theorem split_rep_update (j:Fin 4) (y:UnitAddTorus (Fin 3)) (t:ℝ):
    let x:=circleRep ((splitCircle j).symm (0,y))
    ActualNativeTorusLift.circleMap (Function.update x j t)=((splitCircle j).symm ((t:UnitAddCircle),y)):=by
  intro x
  apply (splitCircle j).injective
  simp only [MeasurableEquiv.apply_symm_apply]
  have hx:ActualNativeTorusLift.circleMap x=((splitCircle j).symm (0,y)):=circleRep_right _
  have hs:splitCircle j (ActualNativeTorusLift.circleMap x)=(0,y):=by rw [hx,MeasurableEquiv.apply_symm_apply]
  change (ActualNativeTorusLift.circleMap (Function.update x j t) j,fun i=>ActualNativeTorusLift.circleMap (Function.update x j t) (j.succAbove i))=((t:UnitAddCircle),y)
  have hy: (fun i=>ActualNativeTorusLift.circleMap x (j.succAbove i))=y:=congrArg Prod.snd hs
  congr 1
  · simp [ActualNativeTorusLift.circleMap]
  · rw [←hy]
    funext i
    simp [ActualNativeTorusLift.circleMap,Function.update_of_ne (Fin.succAbove_ne _ _)]

/-- Actual four coordinate shifts of the genuine periodic complex
symbol, with the true momentum factor 2π. This produces the actual
Haar coefficient bound, rather than requiring a fitted Fourier series. -/
theorem strip_Haar_actual_bound (F:CArgs→ℂ) (a A b:ℝ) (ha:0<a) (hb:0<b) (hba:b<a)
    (hF:∀ p:CArgs,(∀ i,|(p i).im|<a)→DifferentiableAt ℂ F p)
    (hPer:∀ (p:CArgs) (m:Fin 4→ℤ),F (fun i=>p i+(m i:ℂ)*(2*(Real.pi:ℂ)))=F p)
    (hBound:∀ p:CArgs,(∀ i,|(p i).im|≤b)→‖F p‖≤A)
    (n:Fin 4→ℤ):
    let f:=liftTorusContinuous (fun x=>F (complexPoint x 0))
      (continuous_iff_continuousAt.mpr (fun x=>(hF _ (by intro i; rw [complexPoint_im]; simp [ha])).continuousAt.comp (complexPoint_continuous 0).continuousAt))
      (fun x m=>by
        have h:complexPoint (fun i=>x i+(m i:ℝ)) 0=fun i=>complexPoint x 0 i+(m i:ℂ)*(2*(Real.pi:ℂ)):=by
          funext i;unfold complexPoint;push_cast;ring
        change F (complexPoint (fun i=>x i+(m i:ℝ)) 0)=F (complexPoint x 0)
        rw [h,hPer])
    ‖mFourierCoeff f n‖≤A*Real.exp (-b*∑ i:Fin 4,|(n i:ℝ)|):=by
  intro f
  let G(m:Fin 5):C(ActualNativeTorusLift.Torus,ℂ):=
    liftTorusContinuous (weightedSymbol F n (partialShift n b m.val))
      (weightedSymbol_continuous F n _ a hF (fun i=>(partialShift_bound n b hb.le m.val i).trans_lt hba))
      (weightedSymbol_periodic F hPer n _)
  have hG(m:Fin 5) (x:RealArgs):G m (ActualNativeTorusLift.circleMap x)=weightedSymbol F n (partialShift n b m.val) x:=
    liftTorus_apply _ (weightedSymbol_periodic F hPer n _) x
  apply torus_four_step_bound f n G A b
  · intro x
    let p:=circleRep x
    have hx:ActualNativeTorusLift.circleMap p=x:=circleRep_right _
    rw [←hx,hG]
    have h0:partialShift n b 0=0:=by funext i;simp [partialShift]
    change weightedSymbol F n (partialShift n b (0:ℕ)) p=_
    rw [h0]
    unfold weightedSymbol
    rw [real_char_eq]
    change _=mFourier (-n) (ActualNativeTorusLift.circleMap p) • liftTorus (fun x=>F (complexPoint x 0)) (ActualNativeTorusLift.circleMap p)
    rw [liftTorus_apply]
    · rfl
    · intro x m
      have h:complexPoint (fun i=>x i+(m i:ℝ)) 0=fun i=>complexPoint x 0 i+(m i:ℂ)*(2*(Real.pi:ℂ)):=by funext i;unfold complexPoint;push_cast;ring
      change F (complexPoint (fun i=>x i+(m i:ℝ)) 0)=F (complexPoint x 0)
      rw [h,hPer]
  · intro j
    apply torus_contour_step (G j.castSucc) (G j.succ) j (signedShift n b j/(2*Real.pi))
    intro y
    let x:=circleRep ((splitCircle j).symm (0,y))
    let q:=complexPoint x (partialShift n b j.val)
    let P(z:ℂ):CArgs:=Function.update q j (2*(Real.pi:ℂ)*z)
    let W(z:ℂ):ℂ:=charWeight n (P z)*F (P z)
    have hP:Differentiable ℂ P:=by
      apply differentiable_pi.mpr
      intro i
      by_cases h:i=j
      · subst i; unfold P; simpa only [Function.update_self] using differentiable_id.const_mul _
      · unfold P; simp [Function.update_of_ne h]
    have hs:|signedShift n b j|≤b:=by unfold signedShift;split <;> simp [abs_of_nonneg hb.le]
    have hRect (z:ℂ) (hz:z∈[[0,1]] ×ℂ [[0,signedShift n b j/(2*Real.pi)]]):
        ∀ i,|(P z i).im|<a:=by
      intro i
      by_cases h:i=j
      · subst i
        have hy: z.im∈[[0,signedShift n b j/(2*Real.pi)]]:=hz.2
        have hY:|z.im|≤|signedShift n b j/(2*Real.pi)|:=by
          rcases le_total 0 (signedShift n b j/(2*Real.pi)) with h|h
          · rw [uIcc_of_le h] at hy;rw [abs_of_nonneg hy.1,abs_of_nonneg h];exact hy.2
          · rw [uIcc_of_ge h] at hy;rw [abs_of_nonpos hy.2,abs_of_nonpos h];linarith [hy.1]
        unfold P
        rw [Function.update_self,Complex.mul_im]
        simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.ofReal_ofNat,zero_mul,mul_zero,add_zero]
        norm_num [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
        change |(2*Real.pi)*z.im|<a
        rw [abs_mul,abs_of_nonneg (by positivity:0≤2*Real.pi)]
        have h:=mul_le_mul_of_nonneg_left hY (show 0≤2*Real.pi by positivity)
        rw [abs_div,abs_of_pos (by positivity:0<2*Real.pi)] at h
        have he:2*Real.pi*(|signedShift n b j|/(2*Real.pi))=|signedShift n b j|:=by field_simp
        rw [he] at h
        exact (h.trans hs).trans_lt hba
      · unfold P
        rw [Function.update_of_ne h,show (q i).im=partialShift n b j.val i from complexPoint_im _ _ _]
        exact (partialShift_bound n b hb.le _ i).trans_lt hba
    have hchar:Differentiable ℂ (charWeight n):=by
      unfold charWeight
      exact Complex.differentiable_exp.comp ((Differentiable.sum (fun i (_:i∈Finset.univ)=>
        ((ContinuousLinearMap.proj i:CArgs→L[ℂ]ℂ).differentiable).const_mul _)).const_mul _)
    have hW(z:ℂ) (hz:z∈[[0,1]] ×ℂ [[0,signedShift n b j/(2*Real.pi)]]):
        DifferentiableAt ℂ W z:=((hchar.differentiableAt.comp z (hP z)).mul ((hF _ (hRect z hz)).comp z (hP z)))
    refine ⟨W,?_,?_,?_,?_,?_⟩
    · intro z
      have he:P (z+1)=fun i=>P z i+((if i=j then 1 else 0:ℤ):ℂ)*(2*(Real.pi:ℂ)):=by
        funext i
        by_cases h:i=j
        · subst i; simp [P];ring
        · simp [P,Function.update_of_ne h,h]
      unfold W
      rw [he,charWeight_periodic,hPer]
    · intro z hz
      exact (hW z hz).continuousAt.continuousWithinAt
    · intro z hz
      exact (hW z (by exact ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩)).differentiableWithinAt
    · intro t
      rw [←split_rep_update j y t,hG]
      have he:P (t:ℂ)=complexPoint (Function.update x j t) (partialShift n b j.val):=by
        funext i
        by_cases h:i=j
        · subst i;simp [P,complexPoint,partialShift]
        · simp [P,q,complexPoint,Function.update_of_ne h]
      unfold W weightedSymbol
      rw [he]
      rfl
    · intro t
      rw [←split_rep_update j y t,hG]
      have he:P ((t:ℂ)+(signedShift n b j/(2*Real.pi):ℝ)*Complex.I)=
          complexPoint (Function.update x j t) (partialShift n b (j.val+1)):=by
        funext i
        by_cases h:i=j
        · subst i
          simp [P,complexPoint,partialShift]
          field_simp [Real.pi_ne_zero]
          ring
        · have hh:i.val<j.val+1 ↔ i.val<j.val:=by have hn:i.val≠j.val:=fun hh=>h (Fin.ext hh);omega
          simp [P,q,complexPoint,Function.update_of_ne h,partialShift,hh]
      unfold W weightedSymbol
      rw [he]
      rfl
  · intro x
    let p:=circleRep x
    rw [←circleRep_right x,hG]
    unfold weightedSymbol
    rw [norm_mul,charWeight_norm]
    simp_rw [complexPoint_im]
    change Real.exp (∑ i:Fin 4,(n i:ℝ)*partialShift n b 4 i)*‖F (complexPoint p (partialShift n b 4))‖≤_
    rw [partialShift_full_weight]
    exact (mul_le_mul_of_nonneg_left (hBound _ (fun i=>by rw [complexPoint_im];exact partialShift_bound n b hb.le _ i)) (Real.exp_pos _).le).trans_eq (mul_comm _ _)

#print axioms XuGap.ActualNativeActualContour.partialShift_bound
#print axioms XuGap.ActualNativeActualContour.partialShift_full_weight
#print axioms XuGap.ActualNativeActualContour.split_rep_update
#print axioms XuGap.ActualNativeActualContour.strip_Haar_actual_bound
#print axioms XuGap.ActualNativeActualContour.complexPoint_im
#print axioms XuGap.ActualNativeActualContour.charWeight_periodic
#print axioms XuGap.ActualNativeActualContour.weightedSymbol_periodic
#print axioms XuGap.ActualNativeActualContour.complexPoint_continuous
#print axioms XuGap.ActualNativeActualContour.charWeight_continuous
#print axioms XuGap.ActualNativeActualContour.weightedSymbol_continuous
#print axioms XuGap.ActualNativeActualContour.charWeight_norm
#print axioms XuGap.ActualNativeActualContour.real_char_eq
end
end XuGap.ActualNativeActualContour
