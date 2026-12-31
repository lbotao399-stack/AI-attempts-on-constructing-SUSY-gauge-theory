import FreeAnnHeatSector
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! Exact power of the positive heat reserve for one normal-Wick
insertion. A free curvature derivative of order d pays d+2, a
Majorana derivative pays d+3/2. This is the engineering half-weight,
not a bound on the number of massless particles. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ComplexConjugate SchwartzMap
open LatticeGap LatticeDag.FieldNodes
namespace LinearJets.RadialGaussian

theorem shell_damp_integral(β:ℝ)(hβ:0<β):
    ∫ p:P3,Real.exp(-β*energy p)/energy p ∂shellMeasure=
      1/(2*Real.pi^2*β^2):=by
  let x:R4:=![0,0,0,-β]
  have e:=scalar_shellP3 [] x (by simpa[x] using neg_lt_zero.mpr hβ)
  have h:=congrArg Complex.re e
  have hin:Integrable(fun p:P3=>Real.exp(-β*energy p)/energy p)shellMeasure:=by
    -- exactly the positive scalar damp already used for all shell
    -- derivatives; transfer Euclidean coordinates and scalar measure
    have hi:=FreeScalarShellDerivatives.scalar_positive_damp_integrable β hβ
    have he:Integrable(fun p:P3=>Real.exp(-β*energy p)/energy p)volume:=by
      simpa[FreeScalarShellDerivatives.omega,p3_norm] using
        ((PiLp.volume_preserving_toLp(Fin 3)).integrable_comp_emb
          (MeasurableEquiv.toLp 2 (Fin 3→ℝ)).measurableEmbedding).mpr hi
    exact he.smul_measure (by simp[shellMeasure])
  simp[partials,scalar,normSq,κ,x,shellDer,shellH,Fin.sum_univ_four] at h
  rw[←integral_re] at h
  have hp:Real.pi≠0:=Real.pi_ne_zero
  simp only[Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.div_re,Complex.div_im,Complex.exp_re,Complex.exp_im,Real.cos_zero,
    Real.sin_zero,one_mul,mul_one] at h
  field_simp[hp,hβ.ne'] at h ⊢
  linarith

def dampPower(q:ℕ)(β:ℝ)(p:P3):ℝ:=
  (energy p)^q*Real.exp(-β*energy p)/energy p

def dampConstant(q:ℕ):ℝ:=(q.factorial:ℝ)*2^(q+1)/Real.pi^2

theorem dampPower_bound(q:ℕ)(β:ℝ)(hβ:0<β):
    (∫ p:P3,dampPower q β p∂shellMeasure)≤dampConstant q/β^(q+2):=by
  let C:ℝ:=(q.factorial:ℝ)/(β/2)^q
  have point(p:P3):dampPower q β p≤C*(Real.exp(-(β/2)*energy p)/energy p):=by
    unfold dampPower C
    rw[show -β*energy p=-(β/2)*energy p+(-(β/2)*energy p) by ring,Real.exp_add,
      ←mul_assoc,←mul_div_assoc]
    exact mul_le_mul_of_nonneg_right
      (FreeScalarShellDerivatives.polynomial_heat_bound q _ _ (by positivity)(Real.sqrt_nonneg _))
      (by positivity)
  have h0:Integrable(fun p:P3=>Real.exp(-(β/2)*energy p)/energy p)shellMeasure:=by
    have hi:=FreeScalarShellDerivatives.scalar_positive_damp_integrable (β/2)(by positivity)
    have he:Integrable(fun p:P3=>Real.exp(-(β/2)*energy p)/energy p)volume:=by
      simpa[FreeScalarShellDerivatives.omega,p3_norm] using
        ((PiLp.volume_preserving_toLp(Fin 3)).integrable_comp_emb
          (MeasurableEquiv.toLp 2 (Fin 3→ℝ)).measurableEmbedding).mpr hi
    exact he.smul_measure (by simp[shellMeasure])
  have h1:Integrable(fun p=>C*(Real.exp(-(β/2)*energy p)/energy p))shellMeasure:=h0.const_mul _
  have h2:Integrable(dampPower q β)shellMeasure:=h1.mono'
    (by unfold dampPower energy;fun_prop)
    (Filter.Eventually.of_forall fun p=>by
      rw[Real.norm_eq_abs,abs_of_nonneg (by unfold dampPower;positivity)]
      exact point p)
  calc
    _≤∫ p,C*(Real.exp(-(β/2)*energy p)/energy p) ∂shellMeasure:=
      integral_mono h2 h1 point
    _= C*(1/(2*Real.pi^2*(β/2)^2)):=by
      rw[integral_const_mul,shell_damp_integral _ (by positivity)]
    _=_:=by unfold C dampConstant;rw[pow_add,pow_succ];field_simp[hβ.ne',Real.pi_ne_zero];ring

def factorEvenMoment(β:ℝ)(a:Factor):ℝ:=
  ∫ p:EvenMode,‖evenWave p.1 a p.2‖^2*
    Real.exp(-β*energy p.1)/energy p.1∂evenModeMeasure

def factorOddMoment(β:ℝ)(a:Factor):ℝ:=
  ∫ p:OddMode,‖oddWave p.1 a p.2‖^2*
    Real.exp(-β*energy p.1)/energy p.1∂oddModeMeasure

/-- Schwartz L¹ seminorm control uses the actual Mathlib temperate
volume bound, not a support-dependent constant. -/
theorem schwartz_L1_bound :
    ∃ C:ℝ,0≤C∧∃ S:Finset(ℕ×ℕ),∀ h:Test,
      (∫ x:E4,‖h x‖)≤C*S.sup(schwartzSeminormFamily ℂ E4 ℂ)h:=by
  let N:ℕ:=(volume:Measure E4).integrablePower
  let C:ℝ:=2*(2:ℝ)^N*(∫ x:E4,(1+‖x‖)^(-(N:ℝ)))
  refine⟨C,by unfold C;positivity,{(0,0),(N,0)},fun h=>?_⟩
  have e:=SchwartzMap.integral_pow_mul_iteratedFDeriv_le ℂ (volume:Measure E4) h 0 0
  simp only[pow_zero,one_mul,iteratedFDeriv_zero_eq_comp,Function.comp_apply,
    LinearIsometryEquiv.norm_map,zero_add] at e
  have a:SchwartzMap.seminorm ℂ 0 0 h≤
      ({(0,0),(N,0)}:Finset(ℕ×ℕ)).sup(schwartzSeminormFamily ℂ E4 ℂ)h:=
    Finset.le_sup (by simp)
  have b:SchwartzMap.seminorm ℂ N 0 h≤
      ({(0,0),(N,0)}:Finset(ℕ×ℕ)).sup(schwartzSeminormFamily ℂ E4 ℂ)h:=
    Finset.le_sup (by simp)
  apply e.trans
  dsimp[C,N]
  have hnon:0≤(2:ℝ)^(volume:Measure E4).integrablePower*
      (∫ x:E4,(1+‖x‖)^(-((volume:Measure E4).integrablePower:ℝ))):=by positivity
  nlinarith[mul_le_mul_of_nonneg_left(add_le_add a b) hnon]

#print axioms LinearJets.RadialGaussian.shell_damp_integral
#print axioms LinearJets.RadialGaussian.dampPower_bound
#print axioms LinearJets.RadialGaussian.schwartz_L1_bound
end LinearJets.RadialGaussian

namespace LinearJets.RadialGaussian
theorem dampPower_integrable(q:ℕ)(β:ℝ)(hβ:0<β):Integrable(dampPower q β)shellMeasure:=by
  have h:=polynomial_shell_integrable q (β/2)(by positivity)
  -- weighted scalar form uses the already established scalar
  -- damp at β/2 and reserve polynomial q, not division of an
  -- L¹ wave product by a potentially small momentum.
  have hi:=FreeScalarShellDerivatives.scalar_positive_damp_integrable (β/2)(by positivity)
  have he:Integrable(fun p:P3=>Real.exp(-(β/2)*energy p)/energy p)volume:=by
    simpa[FreeScalarShellDerivatives.omega,p3_norm] using
      ((PiLp.volume_preserving_toLp(Fin 3)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin 3→ℝ)).measurableEmbedding).mpr hi
  have h0:Integrable(fun p:P3=>Real.exp(-(β/2)*energy p)/energy p)shellMeasure:=
    he.smul_measure (by simp[shellMeasure])
  refine (h0.const_mul ((q.factorial:ℝ)/(β/2)^q)).mono'
    (by unfold dampPower energy;fun_prop)
    (Filter.Eventually.of_forall fun p=>?_)
  rw[Real.norm_eq_abs,abs_of_nonneg (by unfold dampPower;positivity)]
  unfold dampPower
  rw[show -β*energy p=-(β/2)*energy p+(-(β/2)*energy p) by ring,Real.exp_add,
    ←mul_assoc,←mul_div_assoc]
  exact mul_le_mul_of_nonneg_right
    (FreeScalarShellDerivatives.polynomial_heat_bound q _ _ (by positivity)(Real.sqrt_nonneg _))
    (by positivity)

theorem evenWave_weighted_bound(ds:List(Fin 4))(ρ σ:Fin 4)(c:Fin 3)
    (β:ℝ)(hβ:0<β):
    factorEvenMoment β(.curv ds ρ σ,c)≤
      (9*32*dampConstant(2*ds.length+1))/β^(2*ds.length+3):=by
  let Q:=2*ds.length+1
  let e:=fun p:EvenMode=>32*dampPower Q β p.1
  have eInt:Integrable e evenModeMeasure:=by
    unfold evenModeMeasure e
    exact ((dampPower_integrable Q β hβ).const_mul 32).prod_const _ (by simp)
  let f:=fun p:EvenMode=>‖evenWave p.1(.curv ds ρ σ,c)p.2‖^2*
    Real.exp(-β*energy p.1)/energy p.1
  have hpoint:∀ᵐ p∂evenModeMeasure,f p≤e p:=by
    have hp:∀ᵐ p∂evenModeMeasure,p.1≠0:=by
      unfold evenModeMeasure
      apply ae_prod_of_ae_ae
      have h:∀ᵐ q∂shellMeasure,q≠0:=by rw[ae_iff];simp[shellMeasure]
      filter_upwards[h] with q hq
      exact Filter.Eventually.of_forall(fun _=>hq)
    filter_upwards[hp] with p hp
    unfold f evenWave e dampPower
    split
    · rw[norm_mul,mul_pow]
      have a:=derivativeWave_bound p.1 ds
      have b:=curvatureWave_sq_bound p.1 hp ρ σ p.2.2
      have hnon:0≤energy p.1:=Real.sqrt_nonneg _
      calc
        _≤ ((energy p.1)^ds.length)^2*(32*energy p.1)*
          Real.exp(-β*energy p.1)/energy p.1:=by gcongr
        _=_:=by rw[Q,pow_add,pow_mul,pow_one];ring
    · simp;positivity
  have fInt:Integrable f evenModeMeasure:=eInt.mono' (by unfold f evenWave;fun_prop)
    (hpoint.mono fun p hp=>by rw[Real.norm_eq_abs,abs_of_nonneg (by unfold f;positivity)];exact hp)
  have h:=integral_mono_ae fInt eInt hpoint
  unfold factorEvenMoment
  apply h.trans
  unfold e evenModeMeasure
  rw[integral_prod _ eInt]
  simp only[integral_const,measureReal_count_singleton,Fintype.card_prod,Fintype.card_fin,
    measureReal_count_univ,smul_eq_mul]
  rw[integral_const_mul]
  have b:=mul_le_mul_of_nonneg_left(dampPower_bound Q β hβ)(by norm_num:0≤9*32)
  simp[Q] at b ⊢
  linarith

theorem oddWave_weighted_bound(ds:List(Fin 4))(α:Fin 4)(c:Fin 3)
    (β:ℝ)(hβ:0<β):
    factorOddMoment β(.gluino ds α,c)≤
      (12*2*dampConstant(2*ds.length))/β^(2*ds.length+2):=by
  let Q:=2*ds.length
  let e:=fun p:OddMode=>2*dampPower Q β p.1
  have eInt:Integrable e oddModeMeasure:=by
    unfold oddModeMeasure e
    exact ((dampPower_integrable Q β hβ).const_mul 2).prod_const _ (by simp)
  let f:=fun p:OddMode=>‖oddWave p.1(.gluino ds α,c)p.2‖^2*
    Real.exp(-β*energy p.1)/energy p.1
  have hpoint:∀ᵐ p∂oddModeMeasure,f p≤e p:=by
    have hp:∀ᵐ p∂oddModeMeasure,p.1≠0:=by
      unfold oddModeMeasure
      apply ae_prod_of_ae_ae
      have h:∀ᵐ q∂shellMeasure,q≠0:=by rw[ae_iff];simp[shellMeasure]
      filter_upwards[h] with q hq
      exact Filter.Eventually.of_forall(fun _=>hq)
    filter_upwards[hp] with p hp
    unfold f oddWave e dampPower
    split
    · rw[norm_mul,mul_pow]
      have a:=derivativeWave_bound p.1 ds
      have b:=spinorWave_sq_bound p.1 hp α p.2.2
      calc
        _≤((energy p.1)^ds.length)^2*2*Real.exp(-β*energy p.1)/energy p.1:=by gcongr
        _=_:=by rw[Q,pow_mul];ring
    · simp;positivity
  have fInt:Integrable f oddModeMeasure:=eInt.mono' (by unfold f oddWave;fun_prop)
    (hpoint.mono fun p hp=>by rw[Real.norm_eq_abs,abs_of_nonneg (by unfold f;positivity)];exact hp)
  have h:=integral_mono_ae fInt eInt hpoint
  unfold factorOddMoment
  apply h.trans
  unfold e oddModeMeasure
  rw[integral_prod _ eInt]
  simp only[integral_const,measureReal_count_singleton,Fintype.card_prod,Fintype.card_fin,
    measureReal_count_univ,smul_eq_mul]
  rw[integral_const_mul]
  have b:=mul_le_mul_of_nonneg_left(dampPower_bound Q β hβ)(by norm_num:0≤12*2)
  simp[Q] at b ⊢
  linarith

#print axioms LinearJets.RadialGaussian.evenWave_weighted_bound
#print axioms LinearJets.RadialGaussian.oddWave_weighted_bound
end LinearJets.RadialGaussian
