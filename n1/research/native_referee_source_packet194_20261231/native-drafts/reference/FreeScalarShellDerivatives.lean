import FreeScalarFourierAllAxes
import FreeCovariancePDE
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Actual all-order differentiation of the scalar shell integral in
the negative old-time half-space. This is the ordered pair convention
for a reflected first slot. The derivative is +ω in old time, −ip_i
in space. Polynomial energy factors are absorbed by reducing the
strict positive time gap, with no singular cutoff at p=0. -/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology
open LatticeGap LinearJets.RadialGaussian
namespace FreeScalarShellDerivatives

abbrev X3:=FreeScalarFourierAllAxes.X3
def omega(p:X3):ℝ:=‖p‖
def spatial(p:X3)(μ:Fin 4):ℝ:=if h:μ.val<3 then p ⟨μ.val,h⟩ else 0
def momentum(p:X3)(μ:Fin 4):ℂ:=
  if μ=3 then (omega p:ℂ) else -Complex.I*(spatial p μ:ℂ)

theorem momentum_bound(p:X3)(μ:Fin 4):‖momentum p μ‖≤omega p:=by
  unfold momentum
  split
  · simp [omega]
  · unfold spatial
    split
    · rw [norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real]
      exact norm_apply_le_norm _ _
    · simp [omega]

def shellLinear(p:X3):R4→L[ℝ]ℂ:=
  ∑ μ:Fin 4,momentum p μ •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj μ))

theorem shellLinear_apply(p:X3)(x:R4):
    shellLinear p x=∑ μ,momentum p μ*(x μ:ℂ):=by
  simp [shellLinear,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply]

theorem shellLinear_basis(p:X3)(μ:Fin 4):
    shellLinear p (Pi.single μ 1)=momentum p μ:=by
  rw [shellLinear_apply]
  simp

theorem shellLinear_real(p:X3)(x:R4):(shellLinear p x).re=x 3*omega p:=by
  rw [shellLinear_apply,Fin.sum_univ_four]
  simp [momentum,spatial,Complex.mul_re,omega]
  ring

theorem shellLinear_norm(p:X3):‖shellLinear p‖≤4*omega p:=by
  apply ContinuousLinearMap.opNorm_le_bound
  · positivity
  · intro x
    rw [shellLinear_apply]
    calc
      _≤ ∑ μ:Fin 4,‖momentum p μ*(x μ:ℂ)‖:=norm_sum_le _ _
      _≤ ∑ μ:Fin 4,omega p*‖x‖:=by
        apply Finset.sum_le_sum
        intro μ _
        rw [norm_mul,Complex.norm_real]
        exact mul_le_mul (momentum_bound _ _) (norm_apply_le_norm _ _) (abs_nonneg _) (norm_nonneg _)
      _=_:=by simp; ring

def coeff(ds:List(Fin 4))(p:X3):ℂ:=(ds.map(momentum p)).prod

theorem coeff_bound(ds:List(Fin 4))(p:X3):‖coeff ds p‖≤(omega p)^ds.length:=by
  induction ds with
  | nil=>simp [coeff]
  | cons μ ds ih=>
    simp only [coeff,List.map_cons,List.prod_cons,norm_mul,List.length_cons,pow_succ] at *
    rw [mul_comm ((omega p)^ds.length)]
    exact mul_le_mul (momentum_bound _ _) ih (norm_nonneg _) (norm_nonneg _)

def jet(ds:List(Fin 4))(x:R4)(p:X3):ℂ:=
  coeff ds p * Complex.exp (shellLinear p x)/(omega p:ℂ)

def jetDer(ds:List(Fin 4))(x:R4)(p:X3):R4→L[ℝ]ℂ:=
  jet ds x p • shellLinear p

theorem jet_hasDeriv(ds:List(Fin 4))(x:R4)(p:X3):
    HasFDerivAt (fun y=>jet ds y p) (jetDer ds x p) x:=by
  have h:HasFDerivAt (fun y=>Complex.exp(shellLinear p y))
      (Complex.exp(shellLinear p x)•shellLinear p) x:=
    (Complex.hasFDerivAt_exp _).comp x (shellLinear p).hasFDerivAt
  convert (h.const_mul (coeff ds p)).div_const (omega p:ℂ) using 1
  ext y
  simp [jetDer,jet,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

theorem jetDer_basis(ds:List(Fin 4))(x:R4)(p:X3)(μ:Fin 4):
    jetDer ds x p (Pi.single μ 1)=jet (μ::ds) x p:=by
  rw [jetDer,ContinuousLinearMap.smul_apply,shellLinear_basis]
  simp [jet,coeff,smul_eq_mul]
  ring

/-- Absorb any fixed polynomial energy factor into half the gap. -/
theorem polynomial_heat_bound(n:ℕ)(a w:ℝ)(ha:0<a)(hw:0≤w):
    w^n*Real.exp(-a*w)≤(n.factorial:ℝ)/a^n:=by
  have A := Real.pow_div_factorial_le_exp (a*w) (mul_nonneg ha.le hw) n
  have hF:0<(n.factorial:ℝ):=by positivity
  have B :=mul_le_mul_of_nonneg_right ((div_le_iff₀ hF).mp A) (Real.exp_pos(-a*w)).le
  rw [show Real.exp(a*w)*(n.factorial:ℝ)*Real.exp(-a*w)=(n.factorial:ℝ) by
    calc
      _=(n.factorial:ℝ)*(Real.exp(a*w)*Real.exp(-a*w)):=by ring
      _=_:=by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]] at B
  apply (le_div_iff₀ (pow_pos ha _)).mpr
  rw [mul_pow] at B
  convert B using 1 <;> ring

theorem jet_bound(ds:List(Fin 4))(τ:ℝ)(ht:0<τ)(x:R4)(hx:x 3≤ -τ)(p:X3):
    ‖jet ds x p‖≤ ((ds.length.factorial:ℝ)/(τ/2)^ds.length) *
      (Real.exp (-(τ/2)*omega p)/omega p):=by
  rw [jet,norm_div,norm_mul,Complex.norm_exp,shellLinear_real,Complex.norm_real,abs_of_nonneg(norm_nonneg _)]
  have e:Real.exp (x 3*omega p)≤Real.exp(-τ*omega p):=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  apply (div_le_div_of_nonneg_right (mul_le_mul (coeff_bound _ _) e (Real.exp_pos _).le (by positivity)) _).trans
  rw [show -τ*omega p=-(τ/2)*omega p+(-(τ/2)*omega p) by ring,Real.exp_add]
  rw [←mul_assoc,←mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (polynomial_heat_bound ds.length _ _ (by positivity)(norm_nonneg _)) (by positivity)

theorem jetDer_bound(ds:List(Fin 4))(τ:ℝ)(ht:0<τ)(x:R4)(hx:x 3≤ -τ)(p:X3):
    ‖jetDer ds x p‖≤
      (4*((ds.length+1).factorial:ℝ)/(τ/2)^(ds.length+1)) *
      (Real.exp (-(τ/2)*omega p)/omega p):=by
  rw [jetDer,norm_smul]
  have a:=mul_le_mul_of_nonneg_left (shellLinear_norm p) (norm_nonneg (jet ds x p))
  apply a.trans
  rw [jet,norm_div,norm_mul,Complex.norm_exp,shellLinear_real,Complex.norm_real,abs_of_nonneg(norm_nonneg _)]
  have e:Real.exp (x 3*omega p)≤Real.exp(-τ*omega p):=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have q:=mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul (coeff_bound _ _) e (Real.exp_pos _).le (by positivity)) (norm_nonneg _))
    (by positivity : 0≤4*omega p)
  apply q.trans
  rw [show -τ*omega p=-(τ/2)*omega p+(-(τ/2)*omega p) by ring,Real.exp_add]
  have h:=polynomial_heat_bound (ds.length+1) (τ/2) (omega p) (by positivity) (norm_nonneg _)
  calc
    _=4*((omega p)^(ds.length+1)*Real.exp (-(τ/2)*omega p))*
      (Real.exp (-(τ/2)*omega p)/omega p):=by rw [pow_succ]; ring
    _≤_:=by gcongr

theorem scalar_positive_damp_integrable(τ:ℝ)(hτ:0<τ):
    Integrable (fun p:X3=>Real.exp(-τ*omega p)/omega p):=by
  have h:= (FreeScalarFourierAllAxes.allAxes_integrable τ hτ 0).norm
  simpa [FreeScalarFourierAllAxes.scalarShell,omega,Complex.norm_real,
    abs_of_nonneg (div_nonneg (Real.exp_pos _).le (norm_nonneg _))] using h

theorem jet_measurable(ds:List(Fin 4))(x:R4):Measurable (jet ds x):=by
  unfold jet coeff shellLinear momentum spatial omega
  fun_prop

theorem jet_integrable(ds:List(Fin 4))(x:R4)(hx:x 3<0):
    Integrable (jet ds x):=by
  let τ:= -x 3
  have hτ:0<τ:=neg_pos.mpr hx
  exact ((scalar_positive_damp_integrable (τ/2) (by positivity)).const_mul
    ((ds.length.factorial:ℝ)/(τ/2)^ds.length)).mono'
      (jet_measurable ds x).aestronglyMeasurable
      (Filter.Eventually.of_forall (jet_bound ds τ hτ x (by simp[τ])))

theorem jet_has_integral_deriv(ds:List(Fin 4))(x:R4)(hx:x 3<0):
    HasFDerivAt (fun y=>∫ p:X3,jet ds y p) (∫ p:X3,jetDer ds x p) x ∧
      Integrable (jetDer ds x):=by
  classical
  let τ:= -(x 3)/2
  have hτ:0<τ:=by dsimp[τ]; linarith
  let U:Set R4:={y|y 3 < -τ}
  have hU:U∈𝓝 x:=(isOpen_lt (continuous_apply _) continuous_const).mem_nhds
    (by dsimp[U,τ];linarith)
  let bound:=fun p:X3=>(4*((ds.length+1).factorial:ℝ)/(τ/2)^(ds.length+1))*
    (Real.exp (-(τ/2)*omega p)/omega p)
  have hb:Integrable bound:=(scalar_positive_damp_integrable (τ/2)(by positivity)).const_mul _
  have hm:∀ᶠ y in 𝓝 x,AEStronglyMeasurable (jet ds y) volume:=
    Filter.Eventually.of_forall fun y=>(jet_measurable ds y).aestronglyMeasurable
  have hd:Measurable (jetDer ds x):=by unfold jetDer shellLinear momentum spatial omega; fun_prop
  have h:=hasFDerivAt_integral_of_dominated_of_fderiv_le hU hm (jet_integrable ds x hx)
    hd.aestronglyMeasurable (Filter.Eventually.of_forall fun p y he=>jetDer_bound ds τ hτ y he.le p)
    hb (Filter.Eventually.of_forall fun p y _=>jet_hasDeriv ds y p)
  have hi:Integrable (jetDer ds x):= hb.mono' hd.aestronglyMeasurable
    (Filter.Eventually.of_forall (jetDer_bound ds τ hτ x (by dsimp[τ];linarith)))
  exact ⟨h,hi⟩

theorem derivative_integral(ds:List(Fin 4))(x:R4)(hx:x 3<0)(μ:Fin 4):
    partial μ (fun y=>∫ p:X3,jet ds y p) x=∫ p:X3,jet (μ::ds) x p:=by
  obtain ⟨h,hi⟩:=jet_has_integral_deriv ds x hx
  unfold partial
  rw [h.fderiv,ContinuousLinearMap.integral_apply hi]
  simp_rw [jetDer_basis]

#print axioms FreeScalarShellDerivatives.polynomial_heat_bound
#print axioms FreeScalarShellDerivatives.derivative_integral
end FreeScalarShellDerivatives

namespace FreeScalarShellDerivatives
def spatialRead(x:R4):X3:=WithLp.toLp 2 (fun i:Fin 3=>x (Fin.castSucc i))

theorem spatialRead_sq(x:R4):‖spatialRead x‖^2=(x 0)^2+(x 1)^2+(x 2)^2:=by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  rfl

theorem shellLinear_explicit(x:R4)(p:X3):
    shellLinear p x=(x 3*omega p:ℝ)-Complex.I*(⟪spatialRead x,p⟫_ℝ:ℂ):=by
  rw [shellLinear_apply,Fin.sum_univ_four]
  simp [momentum,spatial,spatialRead,EuclideanSpace.inner_eq_star_dotProduct,Fin.sum_univ_three]
  ring

theorem jet0_shell(x:R4)(p:X3):
    jet [] x p=FreeScalarFourierAllAxes.scalarShell (-x 3) (spatialRead x) p:=by
  rw [jet,shellLinear_explicit,coeff,List.map_nil,List.prod_nil,one_mul]
  unfold FreeScalarFourierAllAxes.scalarShell omega
  rw [sub_eq_add_neg,Complex.exp_add,←Complex.ofReal_exp,←Complex.ofReal_div]
  ring

theorem scalar_shell(x:R4)(hx:x 3<0):
    scalar x= (1/(4*(Real.pi:ℂ)^3))*(∫ p:X3,jet [] x p):=by
  simp_rw [jet0_shell]
  rw [FreeScalarFourierAllAxes.allAxes_integral _ (neg_pos.mpr hx)]
  have d:(normSq x:ℂ)=((-x 3:ℝ):ℂ)^2+(‖spatialRead x‖:ℂ)^2:=by
    push_cast
    norm_cast
    rw [normSq,Fin.sum_univ_four,spatialRead_sq]
    ring
  rw [scalar,d]
  unfold κ
  have hπ:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  field_simp [hπ]
  ring

theorem scalar_partials_shell(ds:List(Fin 4))(x:R4)(hx:x 3<0):
    partials ds scalar x=(1/(4*(Real.pi:ℂ)^3))*(∫ p:X3,jet ds x p):=by
  induction ds generalizing x with
  | nil=>exact scalar_shell x hx
  | cons μ ds ih=>
    let U:Set R4:={y|y 3<0}
    have e:(partials ds scalar)=ᶠ[𝓝 x] (fun y=>(1/(4*(Real.pi:ℂ)^3))*(∫ p:X3,jet ds y p)):=
      ((isOpen_lt (continuous_apply _) continuous_const).mem_nhds hx).mono fun y hy=>ih y hy
    change partial μ (partials ds scalar) x=_
    unfold partial
    rw [e.fderiv_eq]
    have h:=derivative_integral ds x hx μ
    have hd:DifferentiableAt ℝ (fun y=>∫ p:X3,jet ds y p) x:=
      (jet_has_integral_deriv ds x hx).1.differentiableAt
    rw [fderiv_const_mul hd]
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
    exact congrArg ((1/(4*(Real.pi:ℂ)^3))*·) h

end FreeScalarShellDerivatives
