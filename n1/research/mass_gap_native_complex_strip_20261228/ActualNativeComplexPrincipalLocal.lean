import XuGap.ActualNativeComplexFilled
import XuGap.ActualNativePrincipalFill
namespace XuGap.ActualNativeComplexPrincipalLocal
noncomputable section
open Complex Metric Set
open scoped BigOperators
open XuGap.ActualNativeComplexAlias XuGap.ActualNativeComplexAliasSum
open XuGap.ActualNativeComplexCone XuGap.ActualNativeComplexWilson
open XuGap.ActualNativeWilsonScaledDenominator XuGap.ActualNativeStripSeparation
open XuGap.ActualNativeComplexFilled

def oneBox (k:ℕ) (z:ℂ):ℂ:=complexDirichletBox k (z/((2*k+1:ℕ):ℂ))

theorem oneBox_zero (k:ℕ):oneBox k 0=1:=by
  unfold oneBox
  rw [zero_div]
  simpa [XuGap.NativeSmoothBandDirichlet947.dirichletBox_zero] using (dirichlet_real k 0)

theorem oneBox_strip (k:ℕ) (z:ℂ) (hz:|z.im|≤2):
    ‖oneBox k z‖≤Real.exp 1:=by
  unfold oneBox
  have hm : 0<((2*k+1:ℕ):ℝ):=by positivity
  have h:=complexDirichletBox_strip k (z/((2*k+1:ℕ):ℂ))
  have he:(z/((2*k+1:ℕ):ℂ)).im=z.im/((2*k+1:ℕ):ℝ):=by
    exact Complex.div_natCast_im z (2*k+1)
  rw [he,abs_div,abs_of_pos hm] at h
  apply h.trans (Real.exp_le_exp.mpr _)
  rw [←mul_div_assoc]
  apply (div_le_iff₀ hm).mpr
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg k)]

theorem oneBox_diff (k:ℕ):Differentiable ℂ (oneBox k):=
  (complexDirichletBox_differentiable k).comp (differentiable_id.div_const _)

theorem oneBox_near (k:ℕ) (z:ℂ) (hz:|z.im|≤1):
    ‖oneBox k z-1‖≤2*Real.exp 1*‖z‖:=by
  have h0:(0:ℂ)∈closedStrip 1:=by simp [closedStrip]
  have hz':z∈closedStrip 1:=hz
  have hHol:∀ w:ℂ,w∈strip 2→DifferentiableAt ℂ (oneBox k) w:=fun w _=>(oneBox_diff k w)
  have hbound:∀ w:ℂ,w∈strip 2→‖oneBox k w‖≤Real.exp 1:=fun w hw=>oneBox_strip k w (le_of_lt hw)
  have hh:=Convex.norm_image_sub_le_of_norm_deriv_le
    (fun w _=>(oneBox_diff k w))
    (fun w hw=>strip_derivative_bound (oneBox k) 2 (Real.exp 1) (by norm_num) hHol hbound w (by simpa using hw))
    (closedStrip_convex 1) h0 hz'
  rw [oneBox_zero,sub_zero] at hh
  exact hh.trans_eq (by ring)

/-- Uniform principal amplitude deviation before any complex lower
denominator is used. Bound by 32 copies of the actual box factor. -/
theorem prod_near_one {ι:Type} [DecidableEq ι] (s:Finset ι) (f:ι→ℂ)
    (b x:ℝ) (hb:1≤b) (hx:0≤x)
    (hf:∀ i∈s,‖f i‖≤b) (hdf:∀ i∈s,‖f i-1‖≤x):
    ‖(∏ i∈s,f i)-1‖≤(s.card:ℝ)*b^s.card*x:=by
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih =>
    have hf_i:=hf i (Finset.mem_insert_self i s)
    have hdf_i:=hdf i (Finset.mem_insert_self i s)
    have hih:=ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj)) (fun j hj=>hdf j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi,Finset.card_insert_of_not_mem hi]
    calc
      _=‖f i*((∏ j∈s,f j)-1)+(f i-1)‖:=by congr 1;ring
      _≤_:=norm_add_le _ _
      _≤ b*((s.card:ℝ)*b^s.card*x)+x:=by
        rw [norm_mul]
        exact add_le_add (mul_le_mul hf_i hih (norm_nonneg _) (by linarith)) hdf_i
      _≤_:=by
        rw [Nat.cast_succ,pow_succ]
        have hpow:1≤b^(s.card+1):=one_le_pow₀ hb
        rw [pow_succ] at hpow
        nlinarith [mul_le_mul_of_nonneg_right hpow hx]

theorem pAmp_near (k:ℕ) (p:Fin 4→ℂ) (r:ℝ)
    (hr:0≤r) (hp:∀ i,‖p i‖≤r) (hi:∀ i,|(p i).im|≤1):
    ‖pAmp k p-1‖≤(64*Real.exp 1*(Real.exp 1)^36)*r:=by
  let B:=Real.exp 1
  let f (i:Fin 4):ℂ:=oneBox k (p i)
  have hb:1≤B:=by unfold B; exact Real.one_le_exp_iff.mpr (by norm_num)
  have h1(i:Fin 4):‖f i‖≤B:=oneBox_strip k (p i) ((hi i).trans (by norm_num))
  have h2(i:Fin 4):‖f i-1‖≤2*B*r:=(oneBox_near k (p i) (hi i)).trans
      (mul_le_mul_of_nonneg_left (hp i) (by positivity))
  let F:ℂ:=∏ i:Fin 4,f i
  have hF:‖F‖≤B^4:=by
    unfold F
    rw [norm_prod]
    calc
      _≤∏ _i:Fin 4,B:=Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>h1 i)
      _=_:=by simp
  have hFn:‖F-1‖≤4*B^4*(2*B*r):=by
    simpa [F] using prod_near_one (Finset.univ:Finset (Fin 4)) f B (2*B*r) hb
      (by positivity) (fun i _=>h1 i) (fun i _=>h2 i)
  have hh:=prod_near_one (Finset.univ:Finset (Fin 8)) (fun _=>F) (B^4) (4*B^4*(2*B*r))
      (one_le_pow₀ hb) (by positivity) (fun _ _=>hF) (fun _ _=>hFn)
  have hF8:pAmp k p=F^8:=by
    unfold pAmp complexBox q0 F f oneBox complexAliasArg
    simp
  rw [hF8]
  have he:‖F^8-1‖≤8*(B^4)^8*(4*B^4*(2*B*r)):=by simpa using hh
  -- The exact factor from the simple two-stage product is 64 B^37.
  change ‖F^8-1‖≤64*B*B^36*r
  convert he using 1; ring

theorem q0_eq (k:ℕ) (p:Fin 4→ℂ) (i:Fin 4):
    q0 k p i=p i/((2*k+1:ℕ):ℂ):=by simp [q0,complexAliasArg]

theorem pDen_small (k:ℕ) (p:Fin 4→ℂ) (r:ℝ) (_hr:0≤r)
    (hp:∀ i,‖p i‖≤r) (hi:∀ i, |(p i).im|≤uniformWidth):
    ‖pDen k p‖≤4*coneC*r^2:=by
  let M:ℕ:=2*k+1
  have hm:0<M:=by omega
  have hh := scaled_principal_denominator M hm p hi
  have he:q0 k p=fun i=>p i/(M:ℂ):=funext (q0_eq k p)
  rw [←he] at hh
  change ‖pDen k p‖≤coneC*(∑ i:Fin 4,‖p i‖^2) at hh
  have hs:∑ i:Fin 4,‖p i‖^2≤4*r^2:=by
    calc
      _≤∑ _i:Fin 4,r^2:=Finset.sum_le_sum fun i _=>pow_le_pow_left₀ (norm_nonneg _) (hp i) 2
      _=_:=by simp
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hs coneC_pos.le])

theorem pSine_small (k:ℕ) (p:Fin 4→ℂ) (r:ℝ) (_hr:0≤r)
    (hp:∀ i,‖p i‖≤r) (hi:∀ i,|(p i).im|≤1) (i:Fin 4):
    ‖pSine k p i‖≤Real.exp 1*r:=by
  let M:ℕ:=2*k+1
  have hm:0<(M:ℝ):=by positivity
  have hq:|(p i/(M:ℂ)).im|≤1:=by
    rw [Complex.div_natCast_im,abs_div,abs_of_pos hm]
    exact (div_le_self (abs_nonneg _) (by exact_mod_cast (show 1≤M by omega))).trans (hi i)
  unfold pSine
  rw [q0_eq,norm_mul,Complex.norm_natCast]
  change (M:ℝ)*‖Complex.sin (p i/(M:ℂ))‖≤_
  have h:=sin_order_one (p i/(M:ℂ)) hq
  rw [norm_div,Complex.norm_natCast] at h
  calc
    _≤(M:ℝ)*(Real.exp 1*(‖p i‖/(M:ℝ))):=mul_le_mul_of_nonneg_left h hm.le
    _=Real.exp 1*‖p i‖:=by field_simp [hm.ne']
    _≤_:=mul_le_mul_of_nonneg_left (hp i) (Real.exp_pos 1).le

theorem pOther_small (k:ℕ) (p:Fin 4→ℂ) (r:ℝ) (_hr:0≤r)
    (hp:∀ i,‖p i‖≤r) (hi:∀ i,|(p i).im|≤uniformWidth):
    ‖pOther k p-2‖≤4*(coneC+(Real.exp 1)^2)*r^2:=by
  let q:=q0 k p
  have hm:0<((2*k+1:ℕ):ℝ):=by positivity
  have hm1:1≤((2*k+1:ℕ):ℝ):=by exact_mod_cast (show 1≤2*k+1 by omega)
  have hq:∀ i,|(q i).im|≤uniformWidth:=by
    intro i
    simp only [q,q0_eq,Complex.div_natCast_im,abs_div,abs_of_pos hm]
    exact (div_le_self (abs_nonneg _) hm1).trans (hi i)
  have h1:=omegaPlusW_order_two q hq
  have h2:‖complexT q‖≤(Real.exp 1)^2/2*(∑ i:Fin 4,‖q i‖^2):=by
    unfold complexT
    apply (norm_sum_le _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact one_minus_cos_order_two (q i) (by linarith [hq i,uniformWidth_le_half])
  have he:pOther k p-2=(complexOmega q+complexW q)-2*complexT q:=by
    unfold pOther
    change complexOmega q-complexW q-2=_
    rw [complexW_add_one]
    ring
  rw [he]
  have h3:=norm_sub_le (complexOmega q+complexW q) (2*complexT q)
  rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num] at h3
  have hs:∑ i:Fin 4,‖q i‖^2≤4*r^2:=by
    calc
      _≤∑ _i:Fin 4,r^2:=Finset.sum_le_sum fun i _=>pow_le_pow_left₀ (norm_nonneg _) (by
        simp only [q,q0_eq,norm_div,Complex.norm_natCast]
        exact (div_le_self (norm_nonneg _) hm1).trans (hp i)) 2
      _=_:=by simp
  change ‖complexOmega q+complexW q‖≤coneC*(∑ i:Fin 4,‖q i‖^2) at h1
  nlinarith [mul_le_mul_of_nonneg_left hs (show 0≤coneC+(Real.exp 1)^2 by have hc:=coneC_pos; positivity)]

def npBound : ℝ:=boxB^32*(4*Real.exp 1*Real.pi)*XuGap.NativeSmoothBandAliasSum947.axisSum^4

def princLipschitz : ℝ:=1+64*Real.exp 1*(Real.exp 1)^36+
  4*coneC+Real.exp 1+4*(coneC+(Real.exp 1)^2)

theorem npBound_nonneg:0≤npBound:=by unfold npBound; positivity
theorem princLipschitz_pos:0<princLipschitz:=by
  unfold princLipschitz
  have hc:=coneC_pos
  positivity

/-- Actual uniform fill at the only principal soft singularity. The
width and finite nonprincipal cardinality disappear from the bound. -/
theorem regScalar_smallBall (k:ℕ) (p:Fin 4→ℂ) (r:ℝ)
    (hr:0≤r) (hr1:r≤1) (hp:∀ i,‖p i‖≤r)
    (hreal:∀ i,|(p i).re|≤Real.pi)
    (hi:∀ i,|(p i).im|≤Real.pi*coneWidth)
    (hi':∀ i,|(p i).im|≤uniformWidth)
    (hsmall:princLipschitz*r*(11+16*npBound+4*npBound^2)≤1):
    1≤‖regScalar k p‖:=by
  let x:=princLipschitz*r
  have hx:0≤x:=mul_nonneg princLipschitz_pos.le hr
  have hLip:1≤princLipschitz:=by
    unfold princLipschitz
    have hc:=coneC_pos
    nlinarith [Real.exp_pos 1,show 0≤64*Real.exp 1*(Real.exp 1)^36 by positivity]
  have hx1:x≤1:=by
    have hC:0≤npBound:=npBound_nonneg
    have hfac:1≤11+16*npBound+4*npBound^2:=by nlinarith
    exact (le_mul_of_one_le_right hx hfac).trans hsmall
  have him1(i:Fin 4):|(p i).im|≤1:=(hi' i).trans (by linarith [uniformWidth_le_half])
  have hD:‖pDen k p‖≤x:=by
    have h:=pDen_small k p r hr hp hi'
    have hcoef:4*coneC≤princLipschitz:=by
      unfold princLipschitz
      nlinarith [Real.exp_pos 1,coneC_pos,show 0≤64*Real.exp 1*(Real.exp 1)^36 by positivity]
    exact h.trans ((mul_le_mul_of_nonneg_left (show r^2≤r by nlinarith) (by have hc:=coneC_pos; positivity)).trans
      (mul_le_mul_of_nonneg_right hcoef hr))
  have hA:‖pAmp k p-1‖≤x:=by
    apply (pAmp_near k p r hr hp him1).trans
    apply mul_le_mul_of_nonneg_right _ hr
    unfold princLipschitz
    nlinarith [Real.exp_pos 1,coneC_pos]
  have hA0:‖pAmp k p‖≤2:=by
    have h:=norm_add_le (pAmp k p-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at h
    linarith
  have hB:‖pOther k p-2‖≤x:=by
    have h:=pOther_small k p r hr hp hi'
    have hcoef:4*(coneC+(Real.exp 1)^2)≤princLipschitz:=by
      unfold princLipschitz
      nlinarith [Real.exp_pos 1,coneC_pos,show 0≤64*Real.exp 1*(Real.exp 1)^36 by positivity]
    exact h.trans ((mul_le_mul_of_nonneg_left (show r^2≤r by nlinarith) (by have hc:=coneC_pos; positivity)).trans
      (mul_le_mul_of_nonneg_right hcoef hr))
  have hd(i:Fin 4):‖pSine k p i‖≤x:=by
    apply (pSine_small k p r hr hp him1 i).trans
    apply mul_le_mul_of_nonneg_right _ hr
    unfold princLipschitz
    nlinarith [Real.exp_pos 1,coneC_pos,show 0≤64*Real.exp 1*(Real.exp 1)^36 by positivity]
  have hu(i:Fin 4):‖npVector k p i‖≤npBound:=npVector_bound k p hreal hi i
  change 1≤‖XuGap.ActualNativePrincipalFill.reg (pDen k p) (pAmp k p) (pOther k p) (pSine k p) (npVector k p)‖
  exact XuGap.ActualNativePrincipalFill.reg_near_origin_lower _ _ _ _ _ x npBound hx npBound_nonneg hD hA hA0 hB hd hu hsmall

#print axioms XuGap.ActualNativeComplexPrincipalLocal.oneBox_zero
#print axioms XuGap.ActualNativeComplexPrincipalLocal.oneBox_strip
#print axioms XuGap.ActualNativeComplexPrincipalLocal.oneBox_diff
#print axioms XuGap.ActualNativeComplexPrincipalLocal.oneBox_near
#print axioms XuGap.ActualNativeComplexPrincipalLocal.prod_near_one
#print axioms XuGap.ActualNativeComplexPrincipalLocal.pAmp_near
#print axioms XuGap.ActualNativeComplexPrincipalLocal.q0_eq
#print axioms XuGap.ActualNativeComplexPrincipalLocal.pDen_small
#print axioms XuGap.ActualNativeComplexPrincipalLocal.pSine_small
#print axioms XuGap.ActualNativeComplexPrincipalLocal.pOther_small
#print axioms XuGap.ActualNativeComplexPrincipalLocal.npBound_nonneg
#print axioms XuGap.ActualNativeComplexPrincipalLocal.princLipschitz_pos
#print axioms XuGap.ActualNativeComplexPrincipalLocal.regScalar_smallBall
end
end XuGap.ActualNativeComplexPrincipalLocal
