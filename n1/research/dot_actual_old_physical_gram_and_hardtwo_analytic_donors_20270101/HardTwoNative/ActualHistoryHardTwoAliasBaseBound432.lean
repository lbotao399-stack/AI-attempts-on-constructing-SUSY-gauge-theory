import ActualHistoryHardBaseAliasDenominator432

/-! Separate hard-two initial special covariance: 15 true
nonprincipal aliases, no ordinary centered box and no noise.
Uniform numerical cube denominator and actual remainder cap. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualHistSinMiddleLower432 (x:ℝ)(h1:Real.pi/8≤x)(h2:x≤7*Real.pi/8):
    (1/4:ℝ)≤Real.sin x:=by
  have hp:=Real.pi_pos
  by_cases h:x≤Real.pi/2
  · have hs:=Real.mul_le_sin (by linarith) h
    apply (le_trans _ hs)
    field_simp [hp.ne'] <;> nlinarith
  · have hs:=Real.mul_le_sin (x:=Real.pi-x) (by linarith) (by linarith)
    rw [Real.sin_pi_sub] at hs
    apply (le_trans _ hs)
    field_simp [hp.ne'] <;> nlinarith

theorem actualHardTwoAliasWitness432 (l:HistAlias 2)
    (hl:l≠histPrincipalAlias 2 (by decide)):
    ∃i,(l i).val=1:=by
  by_contra h
  push_neg at h
  apply hl
  funext i
  apply Fin.ext
  have hi:=h i
  simp [histPrincipalAlias]
  omega

theorem actualHardTwoNonprincipalDelta432 (p:HistMomentum)(l:HistAlias 2)
    (hl:l≠histPrincipalAlias 2 (by decide))
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤1/100):
    (1/8:ℝ)≤‖histDelta (histAliasMomentum 2 p l)‖:=by
  classical
  let k:=histAliasMomentum 2 p l
  obtain ⟨j,hj⟩:=actualHardTwoAliasWitness432 l hl
  have hre:(k j).re=((p j).re+2*Real.pi)/2:=by
    simp [k,histAliasMomentum,hj,Complex.div_natCast_re,Complex.mul_re]
  have hsin:(1/4:ℝ)≤Real.sin ((k j).re/2):=by
    apply actualHistSinMiddleLower432
    · rw [hre]; linarith [(abs_le.mp (hx j)).1]
    · rw [hre]; linarith [(abs_le.mp (hx j)).2]
  have hS:(1/4:ℝ)≤∑i:Fin 4,4*Real.sin ((k i).re/2)^2:=by
    calc
      _≤4*Real.sin ((k j).re/2)^2:=by
        have h:=pow_le_pow_left₀ (by norm_num : 0≤(1/4:ℝ)) hsin 2
        nlinarith
      _≤_:=Finset.single_le_sum (f:=fun i:Fin 4=>4*Real.sin ((k i).re/2)^2) (fun i _=>by positivity) (Finset.mem_univ j)
  have hi:∀i,|(k i).im|≤1/200:=by
    intro i
    dsimp [k]
    rw [actualHistAliasImag432 2 (by decide) p l i,abs_div]
    norm_num
    linarith [hy i]
  have hE:(∑i:Fin 4,2*(k i).im^2)≤1/5000:=by
    calc
      _≤∑i:Fin 4,2*(1/200:ℝ)^2:=Finset.sum_le_sum (fun i _=>by
        rw [←sq_abs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hi i) 2) (by norm_num))
      _=_:=by norm_num
  have hD:=actualHistDeltaRealLower432 k (fun i=>(hi i).trans (by norm_num))
  rw [Finset.sum_sub_distrib] at hD
  exact (show (1/8:ℝ)≤(histDelta k).re by linarith).trans
    ((le_abs_self _).trans (Complex.abs_re_le_norm _))

theorem actualHardTwoPrincipalAUpper432 (p:HistMomentum)
    (hy:∀i,|(p i).im|≤1/100)(i:Fin 4):
    ‖actualHardTwoPoleSplit.a p i‖≤Real.exp (1/50):=by
  have h1:=actualHistLineProbabilityCap432 2 (histScale 2 p) i
  have h2:=actualHistLineProbabilityCap432 2 (-histScale 2 p) i
  have hi:|((histScale 2 p) i).im|≤1/200:=by
    norm_num [histScale,Complex.div_natCast_im,abs_div]
    linarith [hy i]
  have hb1:‖histLine 2 (histScale 2 p) i‖≤2*Real.exp (1/100):=
    h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num; linarith)) (by norm_num))
  have hb2:‖histLine 2 (-histScale 2 p) i‖≤2*Real.exp (1/100):=
    h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simp; linarith)) (by norm_num))
  change ‖histLine 2 (histScale 2 p) i*histLine 2 (-histScale 2 p) i/4‖≤_
  rw [norm_div,norm_mul]
  norm_num
  apply (div_le_iff₀ (by norm_num:0<(4:ℝ))).mpr
  calc
    _≤(2*Real.exp (1/100))*(2*Real.exp (1/100)):=
      mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
    _=_:=by rw [show (2*Real.exp (1/100))*(2*Real.exp (1/100))=
      4*(Real.exp (1/100)*Real.exp (1/100)) by ring,←Real.exp_add]; norm_num; ring

theorem actualHardTwoRemainderUpper432 (p:HistMomentum)
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤1/100)(i:Fin 4):
    ‖actualHardTwoPoleSplit.rem p i‖≤32*Real.exp (1/50):=by
  classical
  let L:=Finset.univ.erase (histPrincipalAlias 2 (by decide))
  change ‖(∑l∈L,let k:=histAliasMomentum 2 p l
    histLine 2 k i*histLine 2 (-k) i/histDelta k)/16‖≤_
  rw [norm_div]
  norm_num
  apply (div_le_iff₀ (by norm_num:0<(16:ℝ))).mpr
  calc
    _≤∑l∈L,‖histLine 2 (histAliasMomentum 2 p l) i*
        histLine 2 (-histAliasMomentum 2 p l) i/histDelta (histAliasMomentum 2 p l)‖:=norm_sum_le _ _
    _≤∑l∈L,32*Real.exp (1/50):=by
      apply Finset.sum_le_sum
      intro l hl
      let k:=histAliasMomentum 2 p l
      have hne:l≠histPrincipalAlias 2 (by decide):=(Finset.mem_erase.mp hl).1
      have hD:=actualHardTwoNonprincipalDelta432 p l hne hx hy
      have hIm:|(k i).im|≤1/200:=by
        dsimp [k]
        rw [actualHistAliasImag432 2 (by decide) p l i,abs_div]
        norm_num
        linarith [hy i]
      have h1:‖histLine 2 k i‖≤2*Real.exp (1/100):=
        (actualHistLineProbabilityCap432 2 k i).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num; linarith)) (by norm_num))
      have h2:‖histLine 2 (-k) i‖≤2*Real.exp (1/100):=
        (actualHistLineProbabilityCap432 2 (-k) i).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simp; linarith)) (by norm_num))
      change ‖histLine 2 k i*histLine 2 (-k) i/histDelta k‖≤_
      rw [norm_div,norm_mul]
      apply (div_le_iff₀ (show 0<‖histDelta k‖ by linarith)).mpr
      calc
        _≤(2*Real.exp (1/100))*(2*Real.exp (1/100)):=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _=4*Real.exp (1/50):=by
          rw [show (2*Real.exp (1/100))*(2*Real.exp (1/100))=
            4*(Real.exp (1/100)*Real.exp (1/100)) by ring,←Real.exp_add]
          norm_num
        _≤_:=by nlinarith [mul_nonneg (Real.exp_pos (1/50)).le (show 0≤‖histDelta k‖-1/8 by linarith)]
    _≤_:=by
      simp [Finset.sum_const,nsmul_eq_mul]
      have hcard:L.card≤16:=by
        apply (Finset.card_le_univ _).trans
        norm_num [HistAlias,Fintype.card_fun]
      have hc:(L.card:ℝ)≤16:=by exact_mod_cast hcard
      nlinarith [mul_nonneg (Real.exp_pos (1/50)).le (sub_nonneg.mpr hc)]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardTwoRemainderUpper432
