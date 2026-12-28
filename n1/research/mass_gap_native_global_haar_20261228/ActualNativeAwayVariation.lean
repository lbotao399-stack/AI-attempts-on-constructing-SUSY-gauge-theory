import XuGap.ActualNativeAwaySlice
import XuGap.ActualNativeStripSeparation
import XuGap.ActualNativeGraphScalar
namespace XuGap.ActualNativeAwayVariation
noncomputable section
open Complex Set Metric
open scoped BigOperators
open XuGap.ActualNativeComplexCone XuGap.ActualNativeComplexAway
open XuGap.ActualNativeComplexPrincipalLocal XuGap.ActualNativeComplexAliasSum
open XuGap.ActualNativePuncturedPeriodic XuGap.ActualNativeCenteredReduction
open XuGap.ActualNativeAwaySlice XuGap.ActualNativeStripSeparation

def awayRadius (r:ℝ):ℝ:=min (r/4) (coneWidth*r/8)
def awayBound (r:ℝ):ℝ:=npBound+boxB^32*(2*Real.exp 1*Real.pi^2/(r/2))

theorem awayRadius_pos (r:ℝ) (hr:0<r):0<awayRadius r:=by
  unfold awayRadius
  exact lt_min (by positivity) (by have hc:=coneWidth_pos; positivity)

theorem awayBound_nonneg (r:ℝ) (hr:0<r):0≤awayBound r:=by
  unfold awayBound
  have hb:=boxB_pos
  have hn:=npBound_nonneg
  positivity

theorem centered_real_norm_lower (p:Fin 4→ℝ) (q:Fin 4→ℂ) (d:ℝ)
    (hp:∀ i,|p i|≤Real.pi) (hd:0≤d) (hdp:d≤Real.pi/4)
    (hn:∀ i,|(q i).re-p i|≤d):
    ‖p‖-d≤‖fun j:Fin 4=>(centerComplex (q j)).re‖:=by
  let Q:Fin 4→ℝ:=fun j=>(centerComplex (q j)).re
  have hQ:0≤‖Q‖:=norm_nonneg _
  have hpt(i:Fin 4):|p i|≤‖Q‖+d:=by
    have hh:=centered_near_lower (p i) (q i).re d (hp i) hd hdp (hn i)
    have h1:|Q i|≤‖Q‖:=by
      rw [←Real.norm_eq_abs]
      exact (pi_norm_le_iff_of_nonneg hQ).mp le_rfl i
    change |(centerComplex (q i)).re|≤‖Q‖ at h1
    rw [centerComplex_re] at h1
    linarith
  have hn':‖p‖≤‖Q‖+d:=(pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i=>by simpa [Real.norm_eq_abs] using hpt i)
  linarith

/-- Uniform Cauchy estimate on a real torus chart away from the soft
point. The entire Cauchy disc may cross a seam: exact centered periodic
reduction is applied at every point, not a fragile chosen branch. -/
theorem fullGraph_away_derivative (k:ℕ) (p:Fin 4→ℝ) (r:ℝ) (hr:0<r)
    (hR:r≤‖p‖) (hp:∀ i,|p i|≤Real.pi)
    (q:Fin 4→ℂ) (j i:Fin 4)
    (hn:∀ l,(q l).re=p l)
    (hi:∀ l,|(q l).im|≤awayRadius r)
    (w:ℂ) (hwre:w.re=p j) (hwim:|w.im|≤awayRadius r):
    ‖deriv (fun z=>fullGraph k (Function.update q j z) i) w‖≤awayBound r/awayRadius r:=by
  let d:=awayRadius r
  have hd:0<d:=awayRadius_pos r hr
  have hdr:d≤r/4:=min_le_left _ _
  have hdc:d≤coneWidth*r/8:=min_le_right _ _
  have hRp:‖p‖≤Real.pi:=(pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr (fun l=>by simpa [Real.norm_eq_abs] using hp l)
  have hdπ:d≤Real.pi/4:=by linarith [hR.trans hRp]
  have hRhalf:0<r/2:=by positivity
  have hclaim (v:ℂ) (hv:v∈closedBall w d):
      let Q:=Function.update q j v
      let Z:Fin 4→ℂ:=fun l=>centerComplex (Q l)
      r/2≤‖fun l:Fin 4=>(Z l).re‖ ∧
      (∀ l,|(Z l).re|≤Real.pi) ∧
      ∀ l,|(Z l).im|≤coneWidth*(r/2):=by
    let Q:=Function.update q j v
    let Z:Fin 4→ℂ:=fun l=>centerComplex (Q l)
    have hvn:‖v-w‖≤d:=by simpa [mem_closedBall,dist_eq_norm] using hv
    have hnear(l:Fin 4):|(Q l).re-p l|≤d:=by
      by_cases hl:l=j
      · subst l
        unfold Q
        rw [Function.update_self]
        rw [←hwre]
        exact (show |v.re-w.re|≤‖v-w‖ by simpa [Complex.sub_re] using Complex.abs_re_le_norm (v-w)).trans hvn
      · change |(Function.update q j v l).re-p l|≤d
        rw [Function.update_of_ne hl,hn]
        simp [hd.le]
    have hIm(l:Fin 4):|(Q l).im|≤2*d:=by
      by_cases hl:l=j
      · subst l
        unfold Q
        rw [Function.update_self]
        have h:=Complex.abs_im_le_norm (v-w)
        rw [Complex.sub_im] at h
        have ht:=abs_add_le (v.im-w.im) w.im
        rw [sub_add_cancel] at ht
        linarith [hwim]
      · change |(Function.update q j v l).im|≤2*d
        rw [Function.update_of_ne hl]
        linarith [hi l]
    refine ⟨by
      have h:=centered_real_norm_lower p Q d hp hd.le hdπ hnear
      linarith,fun l=>by rw [show (Z l).re=centerReal (Q l).re from centerComplex_re _];exact centered_abs _,?_⟩
    intro l
    rw [show (Z l).im=(Q l).im from centerComplex_im _]
    exact (hIm l).trans (by linarith)
  have hHol(v:ℂ) (hv:v∈closedBall w d):
      DifferentiableAt ℂ (fun z=>fullGraph k (Function.update q j z) i) v:=by
    obtain ⟨hrz,hpz,hiz⟩:=hclaim v hv
    apply fullGraph_slice_center_reduce k q i j v
    let Z:Fin 4→ℂ:=fun l=>centerComplex (Function.update q j v l)
    have hZ : Function.update (fun l=>centerComplex (q l)) j (centerComplex v)=Z:=by
      funext l
      by_cases hl:l=j
      · subst l; simp [Z]
      · simp [Z,Function.update_of_ne hl]
    have h:=fullGraph_centered_diff k Z (r/2) hRhalf hrz hpz hiz i j
    rw [←hZ] at h
    simpa [Function.update_idem] using h
  have hbd(v:ℂ) (hv:v∈closedBall w d):
      ‖fullGraph k (Function.update q j v) i‖≤awayBound r:=by
    obtain ⟨hRZ,hpZ,hiZ⟩:=hclaim v hv
    rw [←centered_complex_fullGraph]
    exact fullGraph_bound k _ (r/2) hRhalf hRZ hpZ hiZ i
  have hcl:closure (ball w d)⊆closedBall w d:=closure_ball_subset_closedBall
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd
    (DifferentiableOn.diffContOnCl (fun v hv=>(hHol v (hcl hv)).differentiableWithinAt))
    (fun v hv=>hbd v (sphere_subset_closedBall hv))

theorem fullGraph_away_vertical (k:ℕ) (z:Fin 4→ℂ) (r b:ℝ)
    (hr:0<r) (hb:0≤b) (hba:b≤awayRadius r)
    (hR:r≤‖fun j:Fin 4=>(z j).re‖)
    (hp:∀ i,|(z i).re|≤Real.pi) (hi:∀ i,|(z i).im|≤b) (i:Fin 4):
    ‖fullGraph k z i-fullGraph k (fun j=>((z j).re:ℂ)) i‖≤
        4*(awayBound r/awayRadius r)*b:=by
  let p:Fin 4→ℝ:=fun j=>(z j).re
  have hstep(j:Fin 4):
      ‖fullGraph k (mixPoint z (j.val+1)) i-fullGraph k (mixPoint z j.val) i‖≤
        (awayBound r/awayRadius r)*b:=by
    let q:=mixPoint z j.val
    have hqre(l:Fin 4):(q l).re=p l:=by unfold q mixPoint p;split <;> simp
    have hqim(l:Fin 4):|(q l).im|≤awayRadius r:=(mixPoint_im_bound z b hb hi j.val l).trans hba
    let c:ℂ:=p j
    let S:Set ℂ:={w:ℂ|w.re=p j ∧ |w.im|≤awayRadius r}
    have hconv:Convex ℝ S:=by
      intro x hx y hy a b ha hb hab
      change (a • x+b • y).re=p j ∧ |(a • x+b • y).im|≤awayRadius r
      have hx':x.re=p j ∧ |x.im|≤awayRadius r:=hx
      have hy':y.re=p j ∧ |y.im|≤awayRadius r:=hy
      rw [Complex.add_re,Complex.smul_re,Complex.smul_re,hx'.1,hy'.1]
      simp only [smul_eq_mul]
      rw [←add_mul,hab,one_mul]
      refine ⟨rfl,?_⟩
      rw [Complex.add_im,Complex.smul_im,Complex.smul_im]
      simp only [smul_eq_mul]
      calc
        _≤|a*x.im|+|b*y.im|:=abs_add_le _ _
        _≤a*awayRadius r+b*awayRadius r:=by
          rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
          exact add_le_add (mul_le_mul_of_nonneg_left hx'.2 ha) (mul_le_mul_of_nonneg_left hy'.2 hb)
        _=_:=by rw [←add_mul,hab,one_mul]
    have hx:c∈S:=by change (c.re=p j ∧ |c.im|≤awayRadius r); simp [c,(awayRadius_pos r hr).le]
    have hy:z j∈S:=⟨rfl,(hi j).trans hba⟩
    have hHol(w:ℂ) (hw:w∈S):DifferentiableAt ℂ (fun v=>fullGraph k (Function.update q j v) i) w:=by
      -- direct centered point derivative, no inference from deriv bound.
      let Q:=Function.update q j w
      have hQr:∀ l,(Q l).re=p l:=by
        intro l
        by_cases hl:l=j
        · subst l; simp [Q,hw.1]
        · simp [Q,Function.update_of_ne hl,hqre]
      have hQi:∀ l,|(Q l).im|≤coneWidth*r:=by
        have hrad:awayRadius r≤coneWidth*r:=(min_le_right _ _).trans (by have hc:=coneWidth_pos; nlinarith [mul_nonneg hc.le hr.le])
        intro l
        by_cases hl:l=j
        · subst l; simpa [Q] using hw.2.trans hrad
        · simpa [Q,Function.update_of_ne hl] using (hqim l).trans hrad
      have hpr:∀ l,|(Q l).re|≤Real.pi:=fun l=>by rw [hQr];exact hp l
      have hRq:r≤‖fun l:Fin 4=>(Q l).re‖:=by rw [show (fun l:Fin 4=>(Q l).re)=p from funext hQr];exact hR
      have h:=fullGraph_centered_diff k Q r hr hRq hpr hQi i j
      simpa [Q,Function.update_idem] using h
    have hh:=Convex.norm_image_sub_le_of_norm_deriv_le hHol
      (fun w hw=>fullGraph_away_derivative k p r hr hR hp q j i hqre hqim w hw.1 hw.2)
      hconv hx hy
    have hn:‖z j-c‖=|(z j).im|:=by
      have he:z j-c=((z j).im:ℂ)*Complex.I:=by
        apply Complex.ext <;> simp [c,p,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
      rw [he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    rw [hn] at hh
    obtain ⟨h1,h2⟩:=mixPoint_update z j
    change ‖fullGraph k (Function.update (mixPoint z j.val) j (z j)) i-
      fullGraph k (Function.update (mixPoint z j.val) j ((z j).re:ℂ)) i‖≤_ at hh
    rw [h1,h2] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hi j) (div_nonneg (awayBound_nonneg r hr) (awayRadius_pos r hr).le))
  have hsum(m:ℕ) (hm:m≤4):
      ‖fullGraph k (mixPoint z m) i-fullGraph k (mixPoint z 0) i‖≤
        (m:ℝ)*((awayBound r/awayRadius r)*b):=by
    induction m with
    | zero=>simp
    | succ m ih=>
      have h1:=hstep ⟨m,by omega⟩
      have h2:=ih (by omega)
      change ‖fullGraph k (mixPoint z (m+1)) i-fullGraph k (mixPoint z m) i‖≤_ at h1
      calc
        _=‖(fullGraph k (mixPoint z (m+1)) i-fullGraph k (mixPoint z m) i)+
             (fullGraph k (mixPoint z m) i-fullGraph k (mixPoint z 0) i)‖:=by congr 1; ring
        _≤_:=norm_add_le _ _
        _≤_:=by rw [Nat.cast_succ];linarith
  simpa only [mixPoint_full,mixPoint_zero,Nat.cast_ofNat,mul_assoc] using hsum 4 le_rfl

/-- The actual punctured graph denominator is nonzero on the full
closed real-complement strip once the explicit uniform Cauchy cost
is paid. -/
theorem actualAwayScalar_lower (k:ℕ) (z:Fin 4→ℂ) (r b:ℝ)
    (hr:0<r) (hb:0≤b) (hba:b≤awayRadius r)
    (hR:r≤‖fun j:Fin 4=>(z j).re‖)
    (hp:∀ i,|(z i).re|≤Real.pi) (hi:∀ i,|(z i).im|≤b)
    (hsmall:8*awayBound r*(4*(awayBound r/awayRadius r)*b)≤1/2):
    1/2≤‖1+XuGap.ActualNativePrincipalFill.dot (fullGraph k z) (fullGraph k z)‖:=by
  let x:Fin 4→ℝ:=fun j=>(z j).re
  let C:=awayBound r
  have hC:0≤C:=awayBound_nonneg r hr
  have hrad:awayRadius r≤coneWidth*(r/2):=(min_le_right _ _).trans (by have hc:=coneWidth_pos; nlinarith [mul_nonneg hc.le hr.le])
  have hv(i:Fin 4):‖fullGraph k z i‖≤C:=fullGraph_bound k z (r/2) (by positivity)
    (by linarith) hp (fun j=>(hi j).trans (hba.trans hrad)) i
  have hw(i:Fin 4):|XuGap.NativeActualSmoothBand947.smoothBandWidth k x i|≤C:=by
    have h:=fullGraph_bound k (fun j=>(x j:ℂ)) (r/2) (by positivity)
      (by simp [x];linarith) (by simpa [x] using hp)
      (fun j=>by simp;have hc:=coneWidth_pos; positivity) i
    rw [fullGraph_real k x hp,Complex.norm_real,Real.norm_eq_abs] at h
    exact h
  have he(i:Fin 4):‖fullGraph k z i-(XuGap.NativeActualSmoothBand947.smoothBandWidth k x i:ℂ)‖≤4*(C/awayRadius r)*b:=by
    have hh:=fullGraph_away_vertical k z r b hr hb hba hR hp hi i
    rw [fullGraph_real k x hp] at hh
    exact hh
  exact XuGap.ActualNativeGraphScalar.graph_scalar_stable (fullGraph k z)
    (XuGap.NativeActualSmoothBand947.smoothBandWidth k x) C _ hC
    (by have hd:=awayRadius_pos r hr;positivity) hv hw he hsmall

#print axioms XuGap.ActualNativeAwayVariation.awayRadius_pos
#print axioms XuGap.ActualNativeAwayVariation.awayBound_nonneg
#print axioms XuGap.ActualNativeAwayVariation.centered_real_norm_lower
#print axioms XuGap.ActualNativeAwayVariation.fullGraph_away_derivative
#print axioms XuGap.ActualNativeAwayVariation.fullGraph_away_vertical
#print axioms XuGap.ActualNativeAwayVariation.actualAwayScalar_lower
end
end XuGap.ActualNativeAwayVariation
