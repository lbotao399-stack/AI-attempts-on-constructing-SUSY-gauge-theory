import XuGap.ActualNativeGlobalBand
import XuGap.ActualNativeComplexJoint
import XuGap.ActualNativeGlobalCenter
namespace XuGap.ActualNativeGlobalOperator
noncomputable section
open Complex Filter Topology Set Metric
open scoped BigOperators
open XuGap.ActualNativeComplexAliasSum XuGap.ActualNativeComplexCone
open XuGap.ActualNativeComplexWilson XuGap.ActualNativeComplexFilled
open XuGap.ActualNativeComplexPrincipalLocal XuGap.ActualNativeComplexOperator
open XuGap.ActualNativePrincipalFill XuGap.ActualNativePuncturedPeriodic
open XuGap.ActualNativeCenteredReduction XuGap.ActualNativeAwaySlice
open XuGap.ActualNativeAwayVariation XuGap.ActualNativeGlobalBand
open XuGap.ActualNativeComplexJoint XuGap.ActualNativeGlobalCenter
open XuGap.NativeActualSmoothBand947 XuGap.NativeSmoothBandRealDenom947
open XuGap.MagneticSpin947 XuGap.MagneticGammaHermitian947

theorem globalApply_real (k:ℕ) (p:Fin 4→ℝ) (v:Spin) (hp:∀ i,|p i|≤Real.pi):
    globalApply k (fun i=>(p i:ℂ)) v=smoothBandOperator k p v:=by
  -- The boundary case p_i=+π is related by exact complete raw alias
  -- periodicity; inside the open cube the equality is definitional.
  let q:Fin 4→ℂ:=fun i=>centerComplex (p i:ℂ)
  have hq:∀ i,|(q i).re|≤Real.pi:=fun i=>by rw [show (q i).re=centerReal (p i) by simp [q,centerComplex_re]]; exact centered_abs _
  by_cases hh:∀ i,p i<Real.pi
  · have he:q=fun i=>(p i:ℂ):=by
      funext i
      exact centerComplex_eq _ (by simpa using (abs_le.mp (hp i)).1) (by simpa using hh i)
    unfold globalApply
    change filledApply k q v=_
    rw [he]
    exact filledApply_real k p v hp
  · -- true seam p_i=π gives p real norm π, so punctured graph relation.
    push_neg at hh
    obtain ⟨i,hi⟩:=hh
    have hpi:p i=Real.pi:=le_antisymm (abs_le.mp (hp i)).2 hi
    have hR:centralRadius≤‖p‖:=by
      have h:|p i|≤‖p‖:=by rw [←Real.norm_eq_abs]; exact (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mp le_rfl i
      rw [hpi,abs_of_pos Real.pi_pos] at h
      have hc:centralRadius≤1/4:=min_le_left _ _
      linarith [Real.pi_gt_three]
    let pC:Fin 4→ℂ:=fun i=>(p i:ℂ)
    have hR':centralRadius≤‖fun i:Fin 4=>(q i).re‖:=by
      have h := centered_real_norm_lower p pC 0 hp (by norm_num) (by positivity) (fun i=>by simp [pC])
      change ‖p‖-0≤‖fun i:Fin 4=>(q i).re‖ at h
      linarith
    have hA:=all_alias_cone k pC centralRadius centralRadius_pos hR hp (fun i=>by simp [pC];have hc:=coneWidth_pos;have hcr:=centralRadius_pos;positivity) 0 (centeredAliases_zero k)
    have hB:=all_alias_cone k q centralRadius centralRadius_pos hR' hq (fun i=>by simp [q,centerComplex_im];have hc:=coneWidth_pos;have hcr:=centralRadius_pos;positivity) 0 (centeredAliases_zero k)
    have hm:((2*k+1:ℕ):ℂ)≠0:=by exact_mod_cast (show 2*k+1≠0 by omega)
    unfold globalApply
    change filledApply k q v=_
    rw [←filledApply_real k p v hp,rawGraph_eq_filled k q v (mul_ne_zero (pow_ne_zero _ hm) hB.2) hB.1,
      rawGraph_eq_filled k pC v (mul_ne_zero (pow_ne_zero _ hm) hA.2) hA.1]
    have hG:fullGraph k q=fullGraph k pC:=funext (centered_complex_fullGraph k pC)
    rw [hG]

/-- The actual nonprincipal denominators stay off the cone pole for
every centered point on the common strip, including near the origin. -/
theorem centered_nonprincipal_good (k:ℕ) (p:Fin 4→ℂ)
    (hp:∀ i,|(p i).re|≤Real.pi) (hi:∀ i,|(p i).im|≤globalWidth):
    (∀ r∈centeredAliases k,∀ l,|(complexAliasArg (2*k+1) p r l).im|≤uniformWidth)∧
    (∀ r∈(centeredAliases k).erase 0,denom (complexAliasArg (2*k+1) p r)≠0):=by
  let M:ℕ:=2*k+1
  have hM:0<M:=by omega
  have hm:0<(M:ℝ):=by exact_mod_cast hM
  have hm1:1≤(M:ℝ):=by exact_mod_cast hM
  constructor
  · intro r _ l
    rw [complexAliasArg_im M hM,abs_div,abs_of_pos hm]
    exact (div_le_self (abs_nonneg _) hm1).trans ((hi l).trans globalWidth_le_uniform)
  · intro r hr
    let q:=complexAliasArg M p r
    let R:=‖fun j:Fin 4=>(q j).re‖
    have hr0:r≠0:=Finset.ne_of_mem_erase hr
    have hreal:∀ j,|(q j).re|≤Real.pi:=fun j=>by
      rw [show (q j).re=aliasArg M (fun l=>(p l).re) r j from complexAliasArg_re M hM p r j]
      exact centeredAliases_arg k (fun l=>(p l).re) hp r (Finset.mem_of_mem_erase hr) j
    have hR:Real.pi/(M:ℝ)≤R:=by
      have hh:=aliasArg_norm_nonprincipal M hM (fun l=>(p l).re) hp r hr0
      have he:(fun j:Fin 4=>(q j).re)=aliasArg M (fun l=>(p l).re) r:=funext (complexAliasArg_re M hM p r)
      change Real.pi/(M:ℝ)≤‖fun j:Fin 4=>(q j).re‖
      rw [he]
      exact hh
    have hR0:0<R:=(div_pos Real.pi_pos hm).trans_le hR
    have hcone:∀ j,|(q j).im|≤coneWidth*R:=by
      intro j
      rw [show (q j).im=(p j).im/(M:ℝ) from complexAliasArg_im M hM p r j,abs_div,abs_of_pos hm]
      calc
        _≤(Real.pi*coneWidth)/(M:ℝ):=div_le_div_of_nonneg_right ((hi j).trans globalWidth_le_cone) hm.le
        _≤_:=by rw [mul_comm Real.pi,mul_div_assoc]; exact mul_le_mul_of_nonneg_left hR coneWidth_pos.le
    have hd:=denom_real_cone q hreal hR0 hcone
    exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by positivity:0<(R/Real.pi)^2) hd))

theorem centered_filled_joint_diff (k:ℕ) (p:Fin 4→ℂ) (v:Spin)
    (hp:∀ i,|(p i).re|≤Real.pi) (hi:∀ i,|(p i).im|≤globalWidth):
    DifferentiableAt ℂ (fun w=>filledApply k w v) p:=by
  obtain ⟨hq,hd⟩:=centered_nonprincipal_good k p hp hi
  exact filledApply_joint_diff k p v hq hd (centered_global_H_nonzero k p hp hi)

theorem globalApply_rawAway (k:ℕ) (p:Fin 4→ℂ) (v:Spin)
    (hR:centralRadius≤‖fun j:Fin 4=>(centerComplex (p j)).re‖)
    (hi:∀ i,|(p i).im|≤globalWidth):
    globalApply k p v=(1+dot (fullGraph k p) (fullGraph k p))⁻¹ •
      (v+Complex.I • complexSlash (fullGraph k p) v):=by
  let q:Fin 4→ℂ:=fun i=>centerComplex (p i)
  have hp:∀ i,|(q i).re|≤Real.pi:=fun i=>by rw [show (q i).re=centerReal (p i).re from centerComplex_re _]; exact centered_abs _
  have hrad:globalWidth≤coneWidth*centralRadius:=globalWidth_le_away.trans ((min_le_right _ _).trans (by have hc:=coneWidth_pos;have hr:=centralRadius_pos; nlinarith [mul_nonneg hc.le hr.le]))
  have him:∀ i,|(q i).im|≤coneWidth*centralRadius:=fun i=>by rw [show (q i).im=(p i).im from centerComplex_im _]; exact (hi i).trans hrad
  have hA:=all_alias_cone k q centralRadius centralRadius_pos hR hp him 0 (centeredAliases_zero k)
  have hm:((2*k+1:ℕ):ℂ)≠0:=by exact_mod_cast (show 2*k+1≠0 by omega)
  unfold globalApply
  change filledApply k q v=_
  rw [rawGraph_eq_filled k q v (mul_ne_zero (pow_ne_zero _ hm) hA.2) hA.1]
  have hG:fullGraph k q=fullGraph k p:=funext (centered_complex_fullGraph k p)
  rw [hG]

/-- Whole raw graph is jointly differentiable at any point whose
centered representative satisfies the away hypothesis. Exact periodic
shift is taken with constant integer vector on the whole argument. -/
theorem fullGraph_joint_diff_reduce (k:ℕ) (p:Fin 4→ℂ) (i:Fin 4) (r:ℝ) (hr:0<r)
    (hR:r≤‖fun j:Fin 4=>(centerComplex (p j)).re‖)
    (hi:∀ l,|(p l).im|≤coneWidth*r):
    DifferentiableAt ℂ (fun w=>fullGraph k w i) p:=by
  let n(l:Fin 4):ℤ:=-centerIndex (p l).re
  let f(w:Fin 4→ℂ):Fin 4→ℂ:=fun l=>w l+(n l:ℂ)*(2*(Real.pi:ℂ))
  let q:Fin 4→ℂ:=fun l=>centerComplex (p l)
  have hf:Differentiable ℂ f:=by
    change Differentiable ℂ (fun w:Fin 4→ℂ=>w+fun l=>(n l:ℂ)*(2*(Real.pi:ℂ)))
    exact differentiable_id.add (differentiable_const _)
  have he:f p=q:=by funext l;simp [f,q,n,centerComplex,sub_eq_add_neg,neg_mul]
  have hp:∀ j,|(q j).re|≤Real.pi:=fun j=>by rw [show (q j).re=centerReal (p j).re from centerComplex_re _];exact centered_abs _
  have him:∀ j,|(q j).im|≤coneWidth*r:=by intro j; rw [show (q j).im=(p j).im from centerComplex_im _];exact hi j
  have hh:=fun a ha=>all_alias_cone k q r hr hR hp him a ha
  have hq:=fullGraph_joint_diff k q i (fun a ha=>(hh a ha).1) (fun a ha=>(hh a ha).2)
  rw [←he] at hq
  have h:=hq.comp p hf.differentiableAt
  simpa only [Function.comp_def,f,fullGraph_vector_shift] using h

theorem globalApply_joint_diff (k:ℕ) (p:Fin 4→ℂ) (v:Spin)
    (hi:∀ l,|(p l).im|<globalWidth):
    DifferentiableAt ℂ (fun w=>globalApply k w v) p:=by
  classical
  let q:Fin 4→ℂ:=fun l=>centerComplex (p l)
  have hq:∀ l,|(q l).re|≤Real.pi:=fun l=>by rw [show (q l).re=centerReal (p l).re from centerComplex_re _];exact centered_abs _
  have hiq:∀ l,|(q l).im|≤globalWidth:=fun l=>by rw [show (q l).im=(p l).im from centerComplex_im _];exact (hi l).le
  by_cases hinside:∀ l,-Real.pi<(q l).re ∧ (q l).re<Real.pi
  · let n(l:Fin 4):ℤ:=centerIndex (p l).re
    let f(w:Fin 4→ℂ):Fin 4→ℂ:=fun l=>w l-(n l:ℂ)*(2*(Real.pi:ℂ))
    have hf:Differentiable ℂ f:=by
      change Differentiable ℂ (fun w:Fin 4→ℂ=>w-fun l=>(n l:ℂ)*(2*(Real.pi:ℂ)))
      exact differentiable_id.sub (differentiable_const _)
    have he:f p=q:=rfl
    have hh:=centered_filled_joint_diff k q v hq hiq
    rw [←he] at hh
    apply (hh.comp p hf.differentiableAt).congr_of_eventuallyEq
    have hloc(l:Fin 4):∀ᶠ w:(Fin 4→ℂ) in 𝓝 p,
        centerComplex (w l)=f w l:=
      ((centerComplex_local_affine (p l) (hinside l).1 (hinside l).2).comp_tendsto (continuous_apply l).continuousAt.tendsto)
    have hloc':∀ᶠ w:(Fin 4→ℂ) in 𝓝 p,∀ l, centerComplex (w l)=f w l:=
      (Filter.eventually_all.2 hloc)
    filter_upwards [hloc'] with w hw
    unfold globalApply
    rw [show (fun l=>centerComplex (w l))=f w from funext hw]
    rfl
  · have hnorm:Real.pi≤‖fun l:Fin 4=>(q l).re‖:=by
      by_contra hn
      apply hinside
      intro j
      have hpt:|(q j).re|≤‖fun l:Fin 4=>(q l).re‖:=by
        rw [←Real.norm_eq_abs]
        exact (pi_norm_le_iff_of_nonneg (norm_nonneg (fun l:Fin 4=>(q l).re))).mp (show ‖fun l:Fin 4=>(q l).re‖≤‖fun l:Fin 4=>(q l).re‖ from le_rfl) j
      exact abs_lt.mp (hpt.trans_lt (lt_of_not_ge hn))
    have hc:centralRadius≤1/4:=min_le_left _ _
    have hR:centralRadius≤‖fun l:Fin 4=>(q l).re‖:=by linarith [Real.pi_gt_three]
    have hr:globalWidth≤coneWidth*centralRadius:=globalWidth_le_away.trans ((min_le_right _ _).trans (by have hc:=coneWidth_pos;have hr:=centralRadius_pos;nlinarith [mul_nonneg hc.le hr.le]))
    have hu(i:Fin 4):DifferentiableAt ℂ (fun w=>fullGraph k w i) p:=
      fullGraph_joint_diff_reduce k p i centralRadius centralRadius_pos hR (fun l=>(hi l).le.trans hr)
    let G(w:Fin 4→ℂ):ℂ:=1+dot (fullGraph k w) (fullGraph k w)
    have hG:DifferentiableAt ℂ G p:=by unfold G dot;exact (differentiableAt_const _).add (DifferentiableAt.sum (fun i _=>(hu i).mul (hu i)))
    have hGl:1/2≤‖G p‖:=by
      unfold G
      rw [←show fullGraph k q=fullGraph k p from funext (centered_complex_fullGraph k p)]
      exact actualAwayScalar_lower k q centralRadius globalWidth centralRadius_pos globalWidth_pos.le globalWidth_le_away hR hq hiq globalWidth_small_cost
    have hGn:G p≠0:=norm_ne_zero_iff.mp (ne_of_gt ((by norm_num:0<(1/2:ℝ)).trans_le hGl))
    let F(w:Fin 4→ℂ):Spin:= (G w)⁻¹ • (v+Complex.I • complexSlash (fullGraph k w) v)
    have hF:DifferentiableAt ℂ F p:=by
      unfold F complexSlash
      exact (hG.inv hGn).smul ((differentiableAt_const _).add ((differentiableAt_const _).smul
        (DifferentiableAt.sum (fun i _=>(hu i).smul (differentiableAt_const _)))))
    apply hF.congr_of_eventuallyEq
    -- choose true neighborhood where centered real torus distance
    -- remains ≥centralRadius and imaginary strip remains strict.
    have himg:∀ᶠ w:(Fin 4→ℂ) in 𝓝 p,∀ l,|(w l).im|≤globalWidth:=by
      apply Filter.eventually_all.2
      intro l
      have hc:Continuous (fun w:Fin 4→ℂ=>|(w l).im|):=
        _root_.continuous_abs.comp (Complex.continuous_im.comp (continuous_apply l : Continuous (fun w:Fin 4→ℂ=>w l)))
      exact hc.continuousAt.tendsto.eventually (Iio_mem_nhds (hi l)) |>.mono (fun _ h=>le_of_lt h)
    let n(l:Fin 4):ℤ:=centerIndex (p l).re
    let f(w:Fin 4→ℂ):Fin 4→ℂ:=fun l=>w l-(n l:ℂ)*(2*(Real.pi:ℂ))
    have hfp:f p=q:=rfl
    have hclose:∀ᶠ w:(Fin 4→ℂ) in 𝓝 p,∀ l,|((f w) l).re-(q l).re|≤Real.pi/4:=by
      apply Filter.eventually_all.2
      intro l
      have hcont:Continuous (fun w:(Fin 4→ℂ)=>|((f w) l).re-(q l).re|):=
        _root_.continuous_abs.comp ((Complex.continuous_re.comp ((continuous_apply l).sub continuous_const)).sub continuous_const)
      have h0:|((f p) l).re-(q l).re|=0:=by rw [hfp,sub_self,abs_zero]
      exact (hcont.continuousAt.tendsto.eventually (Iio_mem_nhds (by rw [h0]; positivity))).mono (fun _ h=>le_of_lt h)
    filter_upwards [himg,hclose] with w hw hcw
    have heq: (fun l=>centerComplex ((f w) l))=fun l=>centerComplex (w l):=by
      funext l
      unfold f
      simpa [sub_eq_add_neg,neg_mul] using centerComplex_period (w l) (-n l)
    have hqnorm:centralRadius≤‖fun l:Fin 4=>(centerComplex (w l)).re‖:=by
      have h:=centered_real_norm_lower (fun l=>(q l).re) (f w) (Real.pi/4)
        hq (by positivity) le_rfl hcw
      rw [show (fun l:Fin 4=>(centerComplex ((f w) l)).re)=
        (fun l:Fin 4=>(centerComplex (w l)).re) from congrArg (fun a:Fin 4→ℂ=>fun l=>(a l).re) heq] at h
      linarith [Real.pi_gt_three]
    exact globalApply_rawAway k w v hqnorm hw

theorem complexSlash_norm (u:Fin 4→ℂ) (v:Spin) (C:ℝ) (h:∀ i,‖u i‖≤C):
    ‖complexSlash u v‖≤4*C*‖v‖:=by
  unfold complexSlash
  calc
    _≤∑ i:Fin 4,‖u i • gamma i v‖:=norm_sum_le _ _
    _≤∑ _i:Fin 4,C*‖v‖:=Finset.sum_le_sum fun i _=>by
      rw [norm_smul,gamma_norm]
      exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)
    _=_:=by simp;ring

def globalBound : ℝ:=max (1+4*(2+npBound)) (2*(1+4*awayBound centralRadius))

theorem globalBound_nonneg:0≤globalBound:=by
  unfold globalBound
  exact (by have hn:=npBound_nonneg; positivity :0≤1+4*(2+npBound)).trans (le_max_left _ _)

theorem globalApply_bound (k:ℕ) (p:Fin 4→ℂ) (v:Spin)
    (hi:∀ l,|(p l).im|≤globalWidth):
    ‖globalApply k p v‖≤globalBound*‖v‖:=by
  let q:Fin 4→ℂ:=fun l=>centerComplex (p l)
  have hp:∀ l,|(q l).re|≤Real.pi:=fun l=>by rw [show (q l).re=centerReal (p l).re from centerComplex_re _];exact centered_abs _
  have hIq:∀ l,|(q l).im|≤globalWidth:=fun l=>by rw [show (q l).im=(p l).im from centerComplex_im _];exact hi l
  by_cases hR:‖fun l:Fin 4=>(q l).re‖≤centralRadius
  · have hH:=centered_near_H k q hp hIq hR
    have hrc:centralRadius≤1/4:=min_le_left _ _
    have hb:globalWidth≤centralRadius:=globalWidth_le_away.trans ((min_le_left _ _).trans (by linarith [centralRadius_pos]))
    let r:=2*centralRadius
    have hr:0≤r:=by unfold r; have hc:=centralRadius_pos; positivity
    have hr1:r≤1:=by unfold r;linarith
    have hnorm(i:Fin 4):‖q i‖≤r:=by
      have h:=norm_add_le ((q i).re:ℂ) (((q i).im:ℂ)*Complex.I)
      rw [Complex.re_add_im,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at h
      have hRe:|(q i).re|≤centralRadius:=by rw [←Real.norm_eq_abs];exact (pi_norm_le_iff_of_nonneg centralRadius_pos.le).mp hR i
      unfold r
      linarith [hRe,(hIq i).trans hb]
    have hsmall:princLipschitz*r≤1:=by
      have h:=min_le_right (1/4:ℝ) (1/(4*princLipschitz*(11+16*npBound+4*npBound^2)))
      have hn:=npBound_nonneg
      have hP:=princLipschitz_pos
      have h' := mul_le_mul_of_nonneg_right h (show 0≤4*princLipschitz*(11+16*npBound+4*npBound^2) by positivity)
      have hden:4*princLipschitz*(11+16*npBound+4*npBound^2)≠0:=by positivity
      rw [div_mul_cancel₀ _ hden] at h'
      change centralRadius*(4*princLipschitz*(11+16*npBound+4*npBound^2))≤1 at h'
      have hfac:1≤11+16*npBound+4*npBound^2:=by nlinarith
      have hnon:0≤princLipschitz*centralRadius:=mul_nonneg princLipschitz_pos.le centralRadius_pos.le
      unfold r
      nlinarith [mul_le_mul_of_nonneg_left hfac hnon]
    have him1(i:Fin 4):|(q i).im|≤1:=(hIq i).trans (globalWidth_le_uniform.trans (by linarith [uniformWidth_le_half]))
    have hU:∀ l,|(q l).im|≤uniformWidth:=fun l=>(hIq l).trans globalWidth_le_uniform
    have hnP(i:Fin 4):‖npVector k q i‖≤npBound:=npVector_bound k q hp (fun l=>(hIq l).trans globalWidth_le_cone) i
    have hD:‖pDen k q‖≤1:=by
      have h:=pDen_small k q r hr hnorm hU
      have hc:4*coneC≤princLipschitz:=by unfold princLipschitz; nlinarith [Real.exp_pos 1,coneC_pos,show 0≤64*Real.exp 1*(Real.exp 1)^36 by positivity]
      exact h.trans (((mul_le_mul_of_nonneg_left (show r^2≤r by nlinarith) (by have hc:=coneC_pos;positivity)).trans (mul_le_mul_of_nonneg_right hc hr)).trans hsmall)
    have hA:‖pAmp k q‖≤2:=by
      have h:=pAmp_near k q r hr hnorm him1
      have hc:64*Real.exp 1*(Real.exp 1)^36≤princLipschitz:=by unfold princLipschitz; nlinarith [Real.exp_pos 1,coneC_pos]
      have hh:=h.trans ((mul_le_mul_of_nonneg_right hc hr).trans hsmall)
      have hA':=norm_add_le (pAmp k q-1) (1:ℂ)
      rw [sub_add_cancel,norm_one] at hA'
      linarith
    have hd(i:Fin 4):‖pSine k q i‖≤1:=by
      have h:=pSine_small k q r hr hnorm him1 i
      have hc:Real.exp 1≤princLipschitz:=by unfold princLipschitz; nlinarith [Real.exp_pos 1,coneC_pos,show 0≤64*Real.exp 1*(Real.exp 1)^36 by positivity]
      exact h.trans ((mul_le_mul_of_nonneg_right hc hr).trans hsmall)
    have hvec(i:Fin 4):‖regVector k q i‖≤2+npBound:=by
      unfold regVector
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul]
      nlinarith [mul_le_mul hA (hd i) (norm_nonneg _) (by norm_num),mul_le_mul hD (hnP i) (norm_nonneg _) (by norm_num)]
    have hS:=complexSlash_norm (regVector k q) v (2+npBound) hvec
    have hnum:‖pDen k q • v+Complex.I • complexSlash (regVector k q) v‖≤(1+4*(2+npBound))*‖v‖:=by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Complex.norm_I,one_mul]
      nlinarith [mul_le_mul_of_nonneg_right hD (norm_nonneg v)]
    have hInv:‖(regScalar k q)⁻¹‖≤1:=by
      rw [norm_inv,inv_le_one₀ (zero_lt_one.trans_le hH)]
      exact hH
    unfold globalApply filledApply
    change ‖(regScalar k q)⁻¹ • (pDen k q • v+Complex.I • complexSlash (regVector k q) v)‖≤_
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hInv).trans (hnum.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v)))
  · have hR':centralRadius≤‖fun l:Fin 4=>(q l).re‖:=le_of_lt (lt_of_not_ge hR)
    have hrad:globalWidth≤coneWidth*(centralRadius/2):=globalWidth_le_away.trans ((min_le_right _ _).trans (by have hc:=coneWidth_pos;have hr:=centralRadius_pos;nlinarith [mul_nonneg hc.le hr.le]))
    have hG(i:Fin 4):‖fullGraph k p i‖≤awayBound centralRadius:=by
      rw [←centered_complex_fullGraph]
      exact fullGraph_bound k q (centralRadius/2) (by have hc:=centralRadius_pos;positivity) (by linarith [centralRadius_pos]) hp (fun l=>(hIq l).trans hrad) i
    have hScalar:1/2≤‖1+dot (fullGraph k p) (fullGraph k p)‖:=by
      rw [←show fullGraph k q=fullGraph k p from funext (centered_complex_fullGraph k p)]
      exact actualAwayScalar_lower k q centralRadius globalWidth centralRadius_pos globalWidth_pos.le globalWidth_le_away hR' hp hIq globalWidth_small_cost
    have hInv:‖(1+dot (fullGraph k p) (fullGraph k p))⁻¹‖≤2:=by
      rw [norm_inv]
      calc
        _≤(1/2:ℝ)⁻¹:=(inv_le_inv₀ ((by norm_num:0<(1/2:ℝ)).trans_le hScalar) (by norm_num:0<(1/2:ℝ))).mpr hScalar
        _=2:=by norm_num
    have hS:=complexSlash_norm (fullGraph k p) v (awayBound centralRadius) hG
    rw [globalApply_rawAway k p v hR' hi,norm_smul]
    have hnum:‖v+Complex.I • complexSlash (fullGraph k p) v‖≤(1+4*awayBound centralRadius)*‖v‖:=by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Complex.norm_I,one_mul]
      nlinarith
    exact (mul_le_mul hInv hnum (norm_nonneg _) (by norm_num)).trans
      (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v))

#print axioms XuGap.ActualNativeGlobalOperator.globalApply_real
#print axioms XuGap.ActualNativeGlobalOperator.centered_nonprincipal_good
#print axioms XuGap.ActualNativeGlobalOperator.centered_filled_joint_diff
#print axioms XuGap.ActualNativeGlobalOperator.globalApply_rawAway
#print axioms XuGap.ActualNativeGlobalOperator.fullGraph_joint_diff_reduce
#print axioms XuGap.ActualNativeGlobalOperator.globalApply_joint_diff
#print axioms XuGap.ActualNativeGlobalOperator.complexSlash_norm
#print axioms XuGap.ActualNativeGlobalOperator.globalBound_nonneg
#print axioms XuGap.ActualNativeGlobalOperator.globalApply_bound
end
end XuGap.ActualNativeGlobalOperator
