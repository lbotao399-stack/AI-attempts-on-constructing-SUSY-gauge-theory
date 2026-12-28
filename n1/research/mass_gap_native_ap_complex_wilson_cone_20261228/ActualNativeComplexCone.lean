import XuGap.ActualNativeWilsonScaledDenominator
import XuGap.NativeSmoothBandRealDenom947
namespace XuGap.ActualNativeComplexCone
noncomputable section
open Set Metric Complex
open XuGap.ActualNativeComplexWilson XuGap.ActualNativeWilsonScaledDenominator
open XuGap.ActualNativeStripSeparation XuGap.NativeOverlapGradientSymbol947
open XuGap.NativeSmoothBandRealDenom947

def denom (q:Fin 4→ℂ):ℂ := complexOmega q+complexW q
def coneC : ℝ := (1+5*(1+Real.exp 1))*((Real.exp 1)^2/2)
def coneRadius : ℝ := min (1/4) (uniformWidth/(4*Real.pi))
def coneWidth : ℝ := min coneRadius (coneRadius/(128*coneC*Real.pi^2))

theorem coneC_pos : 0<coneC :=by unfold coneC; positivity
theorem coneRadius_pos : 0<coneRadius := by
  unfold coneRadius
  exact lt_min (by norm_num) (div_pos uniformWidth_positive (by positivity))
theorem coneWidth_pos : 0<coneWidth :=by
  unfold coneWidth
  exact lt_min coneRadius_pos (div_pos coneRadius_pos (by
    have h:=coneC_pos
    positivity))

/-- Exact real lower bound from the actual native real conical denominator. -/
theorem denom_real_lower (p:Fin 4→ℝ) (hp:∀ i,|p i|≤Real.pi) :
    2*(‖p‖/Real.pi)^2≤‖denom (fun i=>(p i:ℂ))‖ :=by
  have hW : complexW (fun i=>(p i:ℂ))=(wilsonW p:ℂ) :=by
    simp [complexW,wilsonW,wilsonT,wilsonZ,Complex.ofReal_sum]
  unfold denom
  rw [complexOmega_real,hW,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs]
  have h:=wilsonT_norm_lower p hp
  have h' : wilsonT p≤wilsonOmega p+wilsonW p :=by
    unfold wilsonW
    linarith [wilsonOmega_ge_one p]
  have hT:0≤wilsonT p:=(wilsonT_bounds p).1
  rw [abs_of_nonneg (hT.trans h')]
  exact h.trans h'

theorem denom_slice (q:Fin 4→ℂ) (i:Fin 4) (w:ℂ)
    (hq:∀ j,|((Function.update q i w) j).im|≤uniformWidth) :
    DifferentiableAt ℂ (fun v=>denom (Function.update q i v)) w:=by
  have h(j:Fin 4):Differentiable ℂ (fun v:ℂ=>Function.update q i v j):=by
    by_cases hj:j=i
    · subst j; simp [Function.update_self,differentiable_id]
    · simp only [Function.update_of_ne hj];exact differentiable_const _
  have hc(j:Fin 4):Differentiable ℂ (fun v:ℂ=>1-Complex.cos (Function.update q i v j)):=
    (differentiable_const 1).sub (Complex.differentiable_cos.comp (h j))
  have hs (s:Finset (Fin 4)):Differentiable ℂ (fun v:ℂ=>∑ j∈s,(1-Complex.cos (Function.update q i v j))):=by
    induction s using Finset.induction_on with
    | empty=>simp
    | @insert j s hj ih=>simpa [Finset.sum_insert hj] using (hc j).add ih
  unfold denom complexW
  exact (complexOmega_slice_differentiable q i w hq).add
    (((hs Finset.univ).sub (differentiable_const 1)).differentiableAt)

/-- One slice estimate at a true real point of nonzero norm r.
The Cauchy disc radius δ*r spends the native fixed strip reserve. -/
theorem denom_slice_derivative_bound (p:Fin 4→ℝ) (r:ℝ)
    (hr:0<r) (hrπ:r≤Real.pi) (hp:∀ j,|p j|≤r)
    (q:Fin 4→ℂ) (i:Fin 4) (hnear:∀ j,‖q j-(p j:ℂ)‖≤coneRadius*r)
    (w:ℂ) (hw:‖w-(p i:ℂ)‖≤coneRadius*r) :
    ‖deriv (fun v=>denom (Function.update q i v)) w‖≤
      16*coneC*r/coneRadius :=by
  let d:=coneRadius*r
  have hd:0<d:=mul_pos coneRadius_pos hr
  have hδ:(coneRadius:ℝ)≤1/4:=min_le_left _ _
  have hδ2:coneRadius≤uniformWidth/(4*Real.pi):=min_le_right _ _
  have hdp:2*d≤uniformWidth:=by
    have h:=mul_le_mul hδ2 hrπ hr.le (div_nonneg uniformWidth_positive.le (by positivity))
    have heq: uniformWidth/(4*Real.pi)*Real.pi=uniformWidth/4:=by
      field_simp [Real.pi_ne_zero]; ring
    rw [heq] at h
    dsimp [d]
    linarith [uniformWidth_positive]
  have hclose (v:ℂ) (hv:v∈closedBall w d) (j:Fin 4):
      ‖Function.update q i v j-(p j:ℂ)‖≤2*d:=by
    by_cases hji:j=i
    · subst j
      rw [Function.update_self]
      rw [mem_closedBall,dist_eq_norm] at hv
      have he:=norm_add_le (v-w) (w-(p i:ℂ))
      rw [show v-w+(w-(p i:ℂ))=v-(p i:ℂ) by ring] at he
      change ‖w-(p i:ℂ)‖≤d at hw
      linarith
    · rw [Function.update_of_ne hji]
      have h:=hnear j
      change ‖q j-(p j:ℂ)‖≤d at h
      linarith
  have hq (v:ℂ) (hv:v∈closedBall w d) (j:Fin 4):
      |((Function.update q i v) j).im|≤uniformWidth:=by
    have hh:=Complex.abs_im_le_norm (Function.update q i v j-(p j:ℂ))
    simpa using hh.trans ((hclose v hv j).trans hdp)
  have hnorm (v:ℂ) (hv:v∈closedBall w d) (j:Fin 4):
      ‖Function.update q i v j‖≤2*r:=by
    have h:=norm_add_le (Function.update q i v j-(p j:ℂ)) (p j:ℂ)
    rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at h
    have hh:=hclose v hv j
    have hδr:=mul_le_mul_of_nonneg_right hδ hr.le
    dsimp [d] at hh
    linarith [hp j]
  have hC (v:ℂ) (hv:v∈closedBall w d) :
      ‖denom (Function.update q i v)‖≤16*coneC*r^2:=by
    have h:=omegaPlusW_order_two _ (hq v hv)
    change ‖denom (Function.update q i v)‖ ≤ coneC*(∑ j:Fin 4,‖Function.update q i v j‖^2) at h
    have hsum:∑ j:Fin 4,‖Function.update q i v j‖^2≤16*r^2:=by
      calc
        _≤∑ _j:Fin 4,(2*r)^2:=Finset.sum_le_sum fun j _=>pow_le_pow_left₀ (norm_nonneg _) (hnorm v hv j) 2
        _=_:=by simp; ring
    nlinarith [mul_le_mul_of_nonneg_left hsum coneC_pos.le]
  have hcl : closure (ball w d)⊆closedBall w d:=closure_ball_subset_closedBall
  have hh:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd
    (DifferentiableOn.diffContOnCl (fun v hv=>(denom_slice q i v (hq v (hcl hv))).differentiableWithinAt))
    (fun v hv=>hC v (sphere_subset_closedBall hv))
  refine hh.trans_eq ?_
  dsimp [d]
  field_simp [coneRadius_pos.ne',hr.ne']
  ring

/-- A genuine cone: real lower controls the complex denominator on a
smaller angle independent of M. No complex lower inferred solely by
compactness of real momenta. -/
theorem denom_real_cone (z:Fin 4→ℂ)
    (hreal:∀ i,|(z i).re|≤Real.pi)
    (hr:0<‖fun i:Fin 4=>(z i).re‖)
    (hz:∀ i,|(z i).im|≤coneWidth*‖fun j:Fin 4=>(z j).re‖) :
    (‖fun i:Fin 4=>(z i).re‖/Real.pi)^2≤‖denom z‖:=by
  let p:Fin 4→ℝ:=fun i=>(z i).re
  let r:=‖p‖
  have hr0:0<r:=hr
  have hrπ:r≤Real.pi:=(pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr (fun i=>by simpa [p,Real.norm_eq_abs] using hreal i)
  have hp:∀ i,|p i|≤r:=fun i=>by
    simpa [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mp le_rfl i
  have hb:coneWidth≤coneRadius:=min_le_left _ _
  have hz' (i:Fin 4): ‖z i-(p i:ℂ)‖≤coneWidth*r:=by
    have he:z i-(p i:ℂ)=((z i).im:ℂ)*Complex.I:=by
      apply Complex.ext <;> simp [p,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
    rw [he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hz i
  have hstep (k:Fin 4) :
      ‖denom (mixPoint z (k.val+1))-denom (mixPoint z k.val)‖≤
        (16*coneC*r/coneRadius)*(coneWidth*r):=by
    let q:=mixPoint z k.val
    let d:=coneRadius*r
    have hnear:∀ j,‖q j-(p j:ℂ)‖≤d:=by
      intro j
      unfold q mixPoint
      split
      · exact (hz' j).trans (mul_le_mul_of_nonneg_right hb hr0.le)
      · simp [p,d,coneRadius_pos.le,hr0.le, mul_nonneg coneRadius_pos.le hr0.le]
    have hd:0<d:=mul_pos coneRadius_pos hr0
    have hx:(p k:ℂ)∈closedBall (p k:ℂ) d:=mem_closedBall_self hd.le
    have hy:z k∈closedBall (p k:ℂ) d:=by
      rw [mem_closedBall,dist_eq_norm]
      exact (hz' k).trans (mul_le_mul_of_nonneg_right hb hr0.le)
    have hHol(v:ℂ) (hv:v∈closedBall (p k:ℂ) d) :
      DifferentiableAt ℂ (fun w=>denom (Function.update q k w)) v:=by
      apply denom_slice
      intro j
      have hdsmall : d≤uniformWidth :=by
        have h:=mul_le_mul (min_le_right (1/4) (uniformWidth/(4*Real.pi))) hrπ hr0.le (div_nonneg uniformWidth_positive.le (by positivity))
        have heq:uniformWidth/(4*Real.pi)*Real.pi=uniformWidth/4:=by field_simp [Real.pi_ne_zero]; ring
        rw [heq] at h
        exact h.trans (by linarith [uniformWidth_positive])
      by_cases hj:j=k
      · subst j
        rw [Function.update_self]
        have hi:=Complex.abs_im_le_norm (v-(p k:ℂ))
        rw [mem_closedBall,dist_eq_norm] at hv
        simpa using hi.trans (hv.trans hdsmall)
      · rw [Function.update_of_ne hj]
        have hi:=Complex.abs_im_le_norm (q j-(p j:ℂ))
        simpa using hi.trans ((hnear j).trans hdsmall)
    have hv:=Convex.norm_image_sub_le_of_norm_deriv_le hHol
      (fun w hw=>denom_slice_derivative_bound p r hr0 hrπ hp q k hnear w (by simpa [mem_closedBall,dist_eq_norm] using hw))
      (convex_closedBall (p k:ℂ) d) hx hy
    change ‖denom (Function.update (mixPoint z k.val) k (z k))-
        denom (Function.update (mixPoint z k.val) k ((z k).re:ℂ))‖≤_ at hv
    obtain ⟨h1,h2⟩:=mixPoint_update z k
    rw [h1,h2] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left (hz' k) (by have hC:=coneC_pos; have hR:=coneRadius_pos; positivity))
  have hsum (k:ℕ) (hk:k≤4):
      ‖denom (mixPoint z k)-denom (mixPoint z 0)‖ ≤
        (k:ℝ)*((16*coneC*r/coneRadius)*(coneWidth*r)) :=by
    induction k with
    | zero=>simp
    | succ k ih =>
      have h1:=hstep ⟨k,by omega⟩
      have h2:=ih (by omega)
      change ‖denom (mixPoint z (k+1))-denom (mixPoint z k)‖≤_ at h1
      calc
        _=‖(denom (mixPoint z (k+1))-denom (mixPoint z k))+
          (denom (mixPoint z k)-denom (mixPoint z 0))‖:=by congr 1; ring
        _≤_ :=norm_add_le _ _
        _≤_:=by rw [Nat.cast_succ]; linarith
  have hh:=hsum 4 le_rfl
  rw [mixPoint_full,mixPoint_zero] at hh
  have hc:coneWidth≤coneRadius/(128*coneC*Real.pi^2):=min_le_right _ _
  have hcoef:(4:ℝ)*((16*coneC*r/coneRadius)*(coneWidth*r)) ≤ (r/Real.pi)^2:=by
    have h:=mul_le_mul_of_nonneg_right hc hr0.le
    have h' :=mul_le_mul_of_nonneg_left h (show 0≤(4:ℝ)*(16*coneC*r/coneRadius) by have hC:=coneC_pos; have hR:=coneRadius_pos; positivity)
    calc
      _ = 4*(16*coneC*r/coneRadius)*(coneWidth*r):=by ring
      _≤4*(16*coneC*r/coneRadius)*(coneRadius/(128*coneC*Real.pi^2)*r):=h'
      _≤_:=by
        have he:4*(16*coneC*r/coneRadius)*(coneRadius/(128*coneC*Real.pi^2)*r)=(r/Real.pi)^2/2:=by
          field_simp [coneRadius_pos.ne',coneC_pos.ne',Real.pi_ne_zero]
          ring
        rw [he]
        nlinarith [sq_nonneg (r/Real.pi)]
  have hvar:‖denom z-denom (fun i=>(p i:ℂ))‖≤(r/Real.pi)^2:=hh.trans hcoef
  have hlow:=denom_real_lower p hreal
  have hnorm:=norm_add_le (denom (fun i=>(p i:ℂ))-denom z) (denom z)
  rw [sub_add_cancel,norm_sub_rev] at hnorm
  linarith

#print axioms XuGap.ActualNativeComplexCone.coneC_pos
#print axioms XuGap.ActualNativeComplexCone.coneRadius_pos
#print axioms XuGap.ActualNativeComplexCone.coneWidth_pos
#print axioms XuGap.ActualNativeComplexCone.denom_real_lower
#print axioms XuGap.ActualNativeComplexCone.denom_slice
#print axioms XuGap.ActualNativeComplexCone.denom_slice_derivative_bound
#print axioms XuGap.ActualNativeComplexCone.denom_real_cone
end
end XuGap.ActualNativeComplexCone
