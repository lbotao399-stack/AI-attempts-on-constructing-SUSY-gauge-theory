import TargetFreeFlux.ActualFreeWickKernelBind432
import TargetFreeFlux.FreeGaussianSmooth
import ChargeCalibration.WickCurrent

/-! Exact physical derivatives of the actual rational Green kernel.
Use the same R4 coordinate complex covariance as pointRaw, not a
standalone unit-sphere numerical tensor. Source replay pending. -/
namespace ChargeCalibration
open LatticeGap LinearJets.RadialGaussian
open XuGap.ActualFiniteSU2OverlapU01
open scoped ContDiff BigOperators Matrix Topology
noncomputable section

def oldLine (x : R4) (μ : Fin 4) (t : ℝ) : R4 := x+t • Pi.single μ 1

theorem normSq_oldLine (x : R4) (μ : Fin 4) (t : ℝ) :
    normSq (oldLine x μ t)=normSq x + 2*t*x μ+t^2 := by
  classical
  unfold normSq oldLine
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_add]
  simp [Finset.sum_add_distrib, Pi.single_apply]
  ring

theorem oldLine_deriv (x : R4) (μ : Fin 4) :
    HasDerivAt (oldLine x μ) (Pi.single μ 1) 0 := by
  let e : R4 := Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ)
  have h1 : HasDerivAt (fun t : ℝ => t • e) e 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const e
  exact h1.const_add x

theorem partial_eq_oldLine {f : R4→ℂ} (x : R4) (μ : Fin 4)
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv μ f x=deriv (fun t=>f (oldLine x μ t)) 0 := by
  have hx0 : oldLine x μ 0 = x := by simp [oldLine]
  have hf' : HasFDerivAt f (fderiv ℝ f x) (oldLine x μ 0) := by
    rw [hx0]
    exact hf.hasFDerivAt
  have h := hf'.comp_hasDerivAt 0 (oldLine_deriv x μ)
  simpa only [Function.comp_def, partialDeriv] using h.deriv.symm

theorem normSq_oldLine_deriv (x : R4) (μ : Fin 4) :
    HasDerivAt (fun t=>normSq (oldLine x μ t)) (2*x μ) 0 := by
  have hfun : (fun t => normSq (oldLine x μ t)) = fun t => normSq x + 2 * t * x μ + t ^ 2 :=
    funext (normSq_oldLine x μ)
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => normSq x + 2 * t * x μ) (2 * x μ) 0 := by
    have ha := ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).mul_const (x μ)
    simpa only [mul_one, id_eq] using ha.const_add (normSq x)
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ))
  simpa only [add_zero] using h1.fun_add h2

theorem coord_oldLine_deriv (x : R4) (μ ν : Fin 4) :
    HasDerivAt (fun t=>(oldLine x μ t) ν) (if μ=ν then 1 else 0) 0 := by
  by_cases h : μ=ν
  · subst ν
    have hfun : (fun t => (oldLine x μ t) μ) = fun t => x μ + t := by
      funext t; simp [oldLine]
    rw [hfun, if_pos rfl]
    exact (hasDerivAt_id (0 : ℝ)).const_add (x μ)
  · have hfun : (fun t => (oldLine x μ t) ν) = fun _ => x ν := by
      funext t; simp [oldLine, Ne.symm h]
    rw [hfun, if_neg h]
    exact hasDerivAt_const (0 : ℝ) (x ν)

theorem scalar_first (x : R4) (hx : normSq x≠0) (μ : Fin 4) :
    partialDeriv μ scalar x = -2*κ*(x μ:ℂ)/(normSq x:ℂ)^2 := by
  have hxn : x≠0 := by intro h; subst x; simp [normSq] at hx
  have hf : DifferentiableAt ℝ scalar x :=
    (scalar_smooth.contDiffAt (nz_open.mem_nhds hxn)).differentiableAt (by simp)
  rw [partial_eq_oldLine x μ hf]
  have hr := (normSq_oldLine_deriv x μ).ofReal_comp
  have h := hr.fun_inv (Complex.ofReal_ne_zero.mpr (by simpa [oldLine] using hx))
  have hs := h.const_mul κ
  have hfun : (fun t => scalar (oldLine x μ t)) = fun t => κ * ((normSq (oldLine x μ t) : ℂ))⁻¹ :=
    funext fun t => by simp only [scalar, div_eq_mul_inv]
  rw [hfun, hs.deriv]
  simp [oldLine]
  ring

/-- Second and third derivatives follow by the same actual
line differentiation, using equality of the previous formula in
a neighborhood avoiding the origin. -/
def greenHessian (x : R4) (μ ν : Fin 4) : ℂ :=
  -2*κ*δ μ ν/(normSq x:ℂ)^2+
    8*κ*(x μ:ℂ)*(x ν:ℂ)/(normSq x:ℂ)^3

theorem scalar_second (x : R4) (hx : normSq x≠0) (μ ν : Fin 4) :
    partialDeriv μ (partialDeriv ν scalar) x = greenHessian x μ ν := by
  have hxn : x≠0 := by intro h; subst x; simp [normSq] at hx
  have hop : IsOpen {x:R4|normSq x≠0} := isOpen_ne_fun normSq_smooth.continuous continuous_const
  have hs := partial_smooth ν scalar_smooth
  rw [partial_eq_oldLine x μ ((hs.contDiffAt (nz_open.mem_nhds hxn)).differentiableAt (by simp))]
  have he : (fun t => partialDeriv ν scalar (oldLine x μ t)) =ᶠ[𝓝 0]
      (fun t => -2*κ*((oldLine x μ t) ν:ℂ)/(normSq (oldLine x μ t):ℂ)^2) := by
    have hline : Continuous (oldLine x μ) := by unfold oldLine; fun_prop
    have h := (hline.tendsto 0).eventually (hop.mem_nhds (by simpa [oldLine] using hx))
    exact h.mono fun t ht => scalar_first _ ht _
  rw [he.deriv_eq]
  have h1 := (coord_oldLine_deriv x μ ν).ofReal_comp
  have h2 := ((normSq_oldLine_deriv x μ).ofReal_comp).fun_pow 2
  have h := (h1.const_mul (-2*κ)).fun_div h2 (by simpa [oldLine] using pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx))
  rw [h.deriv]
  simp only [greenHessian, oldLine, δ, zero_smul, add_zero, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hnx : (normSq x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  field_simp [hnx]
  ring

def greenThird (x : R4) (μ ν ρ : Fin 4) : ℂ :=
  8*κ*(δ μ ν*(x ρ:ℂ)+δ μ ρ*(x ν:ℂ)+δ ν ρ*(x μ:ℂ))/(normSq x:ℂ)^3-
    48*κ*(x μ:ℂ)*(x ν:ℂ)*(x ρ:ℂ)/(normSq x:ℂ)^4

/-- Literal radial Clifford derivative before contraction with T. -/
def spinorFirst (x : R4) (μ α β : Fin 4) : ℂ :=
  -κ*(∑ γ, gammaSpin μ α γ*oldCinv γ β)/(normSq x:ℂ)^2+
  4*κ*(x μ:ℂ)*(∑ ν,∑ γ,(x ν:ℂ)*gammaSpin ν α γ*oldCinv γ β)/(normSq x:ℂ)^3

end
end ChargeCalibration


namespace ChargeCalibration
open LatticeGap LinearJets.RadialGaussian
open XuGap.ActualFiniteSU2OverlapU01
open scoped ContDiff BigOperators Matrix Topology
noncomputable section

theorem scalar_third (x : R4) (hx : normSq x≠0) (μ ν ρ : Fin 4) :
    partialDeriv μ (partialDeriv ν (partialDeriv ρ scalar)) x=greenThird x μ ν ρ := by
  have hxn : x≠0 := by intro h; subst x; simp [normSq] at hx
  have hop : IsOpen {x:R4|normSq x≠0} := isOpen_ne_fun normSq_smooth.continuous continuous_const
  have hs := partial_smooth ν (partial_smooth ρ scalar_smooth)
  rw [partial_eq_oldLine x μ ((hs.contDiffAt (nz_open.mem_nhds hxn)).differentiableAt (by simp))]
  have hline : Continuous (oldLine x μ) := by unfold oldLine; fun_prop
  have he : (fun t=>partialDeriv ν (partialDeriv ρ scalar) (oldLine x μ t)) =ᶠ[𝓝 0]
    (fun t=>greenHessian (oldLine x μ t) ν ρ) := by
    have h := (hline.tendsto 0).eventually (hop.mem_nhds (by simpa [oldLine] using hx))
    exact h.mono fun t ht => scalar_second _ ht _ _
  rw [he.deriv_eq]
  have hn := (normSq_oldLine_deriv x μ).ofReal_comp
  have hν := (coord_oldLine_deriv x μ ν).ofReal_comp
  have hρ := (coord_oldLine_deriv x μ ρ).ofReal_comp
  have hn2 := hn.fun_pow 2
  have hn3 := hn.fun_pow 3
  have hd2 : ((normSq (oldLine x μ 0):ℂ)^2)≠0 := by
    simpa [oldLine] using pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx)
  have hd3 : ((normSq (oldLine x μ 0):ℂ)^3)≠0 := by
    simpa [oldLine] using pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hx)
  have h1 := (hasDerivAt_const (0:ℝ) (-2*κ*δ ν ρ)).fun_div hn2 hd2
  have h2 := (hν.fun_mul hρ).const_mul (8*κ)
  have h := h1.fun_add (h2.fun_div hn3 hd3)
  have hfun : (fun t => greenHessian (oldLine x μ t) ν ρ) =
      fun t => -2 * κ * δ ν ρ / (normSq (oldLine x μ t) : ℂ) ^ 2 +
        8 * κ * (((oldLine x μ t) ν : ℂ) * ((oldLine x μ t) ρ : ℂ)) / (normSq (oldLine x μ t) : ℂ) ^ 3 :=
    funext fun _ => by simp only [greenHessian, mul_assoc]
  rw [hfun, h.deriv]
  unfold greenThird δ
  simp only [oldLine, zero_smul, add_zero, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hnx : (normSq x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  field_simp [hnx]
  ring

theorem spinor_first (x : R4) (hx : normSq x≠0) (μ α β : Fin 4) :
    partialDeriv μ (spinorKernel α β) x=spinorFirst x μ α β := by
  have hxn : x≠0 := by intro h; subst x; simp [normSq] at hx
  have hs := spinor_smooth α β
  rw [partial_eq_oldLine x μ ((hs.contDiffAt (nz_open.mem_nhds hxn)).differentiableAt (by simp))]
  have hn := ((normSq_oldLine_deriv x μ).ofReal_comp).fun_pow 2
  have hsum : HasDerivAt
    (fun t=>∑ ν : Fin 4,∑ γ : Fin 4,((oldLine x μ t) ν:ℂ)*gammaSpin ν α γ*oldCinv γ β)
    (∑ ν : Fin 4,∑ γ : Fin 4,((if μ=ν then 1 else 0:ℝ):ℂ)*gammaSpin ν α γ*oldCinv γ β) 0 := by
    apply HasDerivAt.fun_sum
    intro ν _
    apply HasDerivAt.fun_sum
    intro γ _
    exact (((coord_oldLine_deriv x μ ν).ofReal_comp).mul_const _).mul_const _
  have h := (hsum.const_mul (-κ)).fun_div hn
    (by simpa [oldLine] using pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx))
  have hfun : (fun t => spinorKernel α β (oldLine x μ t)) =
      fun t => -κ * (∑ ν : Fin 4, ∑ γ : Fin 4, ((oldLine x μ t) ν : ℂ) * gammaSpin ν α γ * oldCinv γ β) /
        (normSq (oldLine x μ t) : ℂ) ^ 2 := funext fun _ => rfl
  rw [hfun, h.deriv]
  have hite : (∑ ν : Fin 4, ∑ γ : Fin 4, ((if μ = ν then 1 else 0 : ℝ) : ℂ) *
      gammaSpin ν α γ * oldCinv γ β) = ∑ γ : Fin 4, gammaSpin μ α γ * oldCinv γ β := by
    rw [Finset.sum_eq_single μ]
    · simp
    · intro ν _ hne; simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ μ) hmem
  rw [hite]
  unfold spinorFirst
  simp [oldLine, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hnx : (normSq x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  field_simp [hnx]
  ring

/-- Actual curvature covariance and its first derivative, in terms
of the proven Hessian and third derivative (no angular substitution). -/
theorem curvature_hessian (x : R4) (hx : normSq x≠0) (ρ σ τ υ : Fin 4) :
    curvatureKernel ρ σ τ υ x =
     -(δ σ υ*greenHessian x ρ τ-δ σ τ*greenHessian x ρ υ-
       δ ρ υ*greenHessian x σ τ+δ ρ τ*greenHessian x σ υ) := by
  unfold curvatureKernel
  simp_rw [scalar_second x hx]

def curvatureFirst (x : R4) (μ ρ σ τ υ : Fin 4) : ℂ :=
  -(δ σ υ*greenThird x μ ρ τ-δ σ τ*greenThird x μ ρ υ-
    δ ρ υ*greenThird x μ σ τ+δ ρ τ*greenThird x μ σ υ)

theorem curvature_first (x : R4) (hx : normSq x≠0) (μ ρ σ τ υ : Fin 4) :
    partialDeriv μ (curvatureKernel ρ σ τ υ) x=curvatureFirst x μ ρ σ τ υ := by
  have hxn : x≠0 := by intro h; subst x; simp [normSq] at hx
  have d (a b : Fin 4) : DifferentiableAt ℝ (partialDeriv a (partialDeriv b scalar)) x :=
    ((partial_smooth a (partial_smooth b scalar_smooth)).contDiffAt
      (nz_open.mem_nhds hxn)).differentiableAt (by simp)
  have hd (a b : Fin 4) :
      HasDerivAt (fun t => partialDeriv a (partialDeriv b scalar) (oldLine x μ t))
        (greenThird x μ a b) 0 := by
    have hx0 : oldLine x μ 0 = x := by simp [oldLine]
    have hf' : HasFDerivAt (partialDeriv a (partialDeriv b scalar))
        (fderiv ℝ (partialDeriv a (partialDeriv b scalar)) x) (oldLine x μ 0) := by
      rw [hx0]
      exact (d a b).hasFDerivAt
    have hcomp := hf'.comp_hasDerivAt 0 (oldLine_deriv x μ)
    rw [← scalar_third x hx μ a b]
    exact hcomp
  have hcurv : DifferentiableAt ℝ (curvatureKernel ρ σ τ υ) x :=
    ((curvature_smooth ρ σ τ υ).contDiffAt (nz_open.mem_nhds hxn)).differentiableAt (by simp)
  rw [partial_eq_oldLine x μ hcurv]
  have htot := ((((hd ρ τ).const_mul (δ σ υ)).fun_sub ((hd ρ υ).const_mul (δ σ τ))).fun_sub
    ((hd σ τ).const_mul (δ ρ υ))).fun_add ((hd σ υ).const_mul (δ ρ τ)) |>.fun_neg
  have hfun : (fun t => curvatureKernel ρ σ τ υ (oldLine x μ t)) =
      fun t => -(δ σ υ * partialDeriv ρ (partialDeriv τ scalar) (oldLine x μ t) -
        δ σ τ * partialDeriv ρ (partialDeriv υ scalar) (oldLine x μ t) -
        δ ρ υ * partialDeriv σ (partialDeriv τ scalar) (oldLine x μ t) +
        δ ρ τ * partialDeriv σ (partialDeriv υ scalar) (oldLine x μ t)) := funext fun _ => rfl
  rw [hfun, htot.deriv]
  rfl

end
end ChargeCalibration


namespace ChargeCalibration
open LatticeGap LinearJets.RadialGaussian
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section

private theorem delta_symm (i j : Fin 4) : δ i j = δ j i := by
  simp [δ, eq_comm]

private theorem greenThird_harmonic (x : R4) (hx : normSq x ≠ 0) (b : Fin 4) :
    ∑ μ : Fin 4, greenThird x μ μ b = 0 := by
  have h : (normSq x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  unfold greenThird
  rw [Finset.sum_sub_distrib]
  simp only [← Finset.sum_div]
  have h1 : ∑ μ : Fin 4, δ μ μ * (x b : ℂ) = 4 * (x b : ℂ) := by
    simp [δ]
  have h2 : ∑ μ : Fin 4, δ μ b * (x μ : ℂ) = (x b : ℂ) := by
    simp [δ]
  have h3 : ∑ μ : Fin 4, (x μ : ℂ) * (x μ : ℂ) * (x b : ℂ) = (normSq x : ℂ) * (x b : ℂ) := by
    simp [normSq, ← Finset.sum_mul]
  have h4 : ∑ μ : Fin 4, 8 * κ * (δ μ μ * (x b : ℂ) + δ μ b * (x μ : ℂ) + δ μ b * (x μ : ℂ)) =
      48 * κ * (x b : ℂ) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, h2]
    ring
  have h5 : ∑ μ : Fin 4, 48 * κ * (x μ : ℂ) * (x μ : ℂ) * (x b : ℂ) =
      48 * κ * (normSq x : ℂ) * (x b : ℂ) := by
    have : ∀ μ : Fin 4, 48 * κ * (x μ : ℂ) * (x μ : ℂ) * (x b : ℂ) =
        48 * κ * ((x μ : ℂ) * (x μ : ℂ) * (x b : ℂ)) := fun _ => by ring
    simp_rw [this, ← Finset.mul_sum, h3]
    ring
  rw [h4, h5]
  field_simp [h]
  ring

private theorem greenThird_symm12 (x : R4) (a b c : Fin 4) :
    greenThird x a b c = greenThird x b a c := by
  unfold greenThird
  rw [delta_symm a b]
  ring

theorem curvature_maxwell_row (x : R4) (hx : normSq x≠0) (σ τ υ : Fin 4) :
    ∑ μ : Fin 4, curvatureFirst x μ μ σ τ υ=0 := by
  unfold curvatureFirst
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  have h1 : ∑ μ : Fin 4, greenThird x μ μ τ = 0 := greenThird_harmonic x hx τ
  have h2 : ∑ μ : Fin 4, greenThird x μ μ υ = 0 := greenThird_harmonic x hx υ
  have h3 : ∑ μ : Fin 4, δ μ υ * greenThird x μ σ τ = greenThird x υ σ τ := by
    simp [δ]
  have h4 : ∑ μ : Fin 4, δ μ τ * greenThird x μ σ υ = greenThird x τ σ υ := by
    simp [δ]
  have h5 : greenThird x τ σ υ = greenThird x υ σ τ := by
    unfold greenThird
    rw [delta_symm τ σ, delta_symm τ υ, delta_symm σ υ]
    ring
  rw [h1, h2, h3, h4, h5]
  ring

theorem curvature_bianchi_row (x : R4) (_hx : normSq x≠0) (a b c τ υ : Fin 4) :
    curvatureFirst x a b c τ υ + curvatureFirst x b c a τ υ+
      curvatureFirst x c a b τ υ=0 := by
  have hab : greenThird x a b τ = greenThird x b a τ := greenThird_symm12 x a b τ
  have hab' : greenThird x a b υ = greenThird x b a υ := greenThird_symm12 x a b υ
  have hbc : greenThird x b c τ = greenThird x c b τ := greenThird_symm12 x b c τ
  have hbc' : greenThird x b c υ = greenThird x c b υ := greenThird_symm12 x b c υ
  have hca : greenThird x c a τ = greenThird x a c τ := greenThird_symm12 x c a τ
  have hca' : greenThird x c a υ = greenThird x a c υ := greenThird_symm12 x c a υ
  unfold curvatureFirst
  rw [hab, hab', hbc, hbc', hca, hca']
  ring

def oldRadius (x : R4) : ℝ := Real.sqrt (normSq x)
def oldNormal (x : R4) : Four := fun μ=>(x μ/oldRadius x:ℝ)

theorem oldRadius_sq (x : R4) (hx : x≠0) : oldRadius x ^ 2=normSq x :=
  Real.sq_sqrt (normSq_pos x hx).le

theorem oldNormal_unit (x : R4) (hx : x≠0) :
    ∑ μ, (oldNormal x μ)^2=1 := by
  unfold oldNormal
  simp only [← Complex.ofReal_pow,div_pow,←Complex.ofReal_sum,←Finset.sum_div]
  rw [oldRadius_sq x hx]
  have hh : ∑ μ : Fin 4, x μ^2=normSq x := by simp [normSq,pow_two]
  rw [hh,div_self (normSq_pos x hx).ne',Complex.ofReal_one]

/-- Exact signed covariance Hessian, equivalent to the actual
position derivative but now expressed in the collaborator's
reflection matrix P(n)=I−2nnᵀ. -/
theorem curvature_mirror (x : R4) (hx : x≠0) (μ j l k : Fin 4) :
    curvatureKernel μ j l k x =
      4*κ/(oldRadius x:ℂ)^4 *
       (mirror (oldNormal x) μ l*mirror (oldNormal x) j k-
        mirror (oldNormal x) μ k*mirror (oldNormal x) j l) := by
  rw [curvature_hessian x (normSq_pos x hx).ne']
  have hr : (oldRadius x:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (normSq_pos x hx)).ne'
  have hq : (normSq x:ℂ)=(oldRadius x:ℂ)^2 := by
    exact_mod_cast (oldRadius_sq x hx).symm
  have hm (a b : Fin 4) : mirror (oldNormal x) a b =
      δ a b - 2 * ((x a : ℂ) * (x b : ℂ)) / (oldRadius x : ℂ) ^ 2 := by
    simp only [mirror, δ, oldNormal, Complex.ofReal_div]
    split_ifs <;> field_simp [hr]
  have hgh (a b : Fin 4) : greenHessian x a b =
      -2 * κ * δ a b / (oldRadius x : ℂ) ^ 4 +
        8 * κ * (x a : ℂ) * (x b : ℂ) / (oldRadius x : ℂ) ^ 6 := by
    simp only [greenHessian, hq]
    field_simp [hr]
  rw [hm μ l, hm j k, hm μ k, hm j l, hgh μ l, hgh μ k, hgh j l, hgh j k]
  field_simp [hr]
  ring

/-- Actual physical first spinor derivative, with old C sign.
The collaborator uses C=-C⁻¹ and absorbs the spinor minus. -/
theorem spinor_gradient (x : R4) (hx : x≠0) (μ α β : Fin 4) :
    spinorFirst x μ α β =
      (κ/(oldRadius x:ℂ)^4)*
        (gradient (oldNormal x) μ * chargeSpin) α β := by
  have hr : (oldRadius x:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (normSq_pos x hx)).ne'
  have hq : (normSq x:ℂ)=(oldRadius x:ℂ)^2 := by
    exact_mod_cast (oldRadius_sq x hx).symm
  have hC : ∀ a b : Fin 4, oldCinv a b = (-chargeSpin) a b :=
    fun a b => congrFun (congrFun oldCinv_eq_charge_inverse a) b
  unfold spinorFirst gradient slash
  simp_rw [hC]
  simp only [Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.neg_apply, smul_eq_mul,
    oldNormal, hq]
  simp [Fin.sum_univ_four]
  field_simp [hr]
  ring

/-- Finite T-pair derivative algebra at arbitrary n. This is the
exact expansion of the physical covariance contraction, before
using n²=1 to evaluate the companion WickCurrent theorem. -/
def angularTPhysical (n : Four) (l : Fin 4) : Dirac :=
  ∑ μ : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
    (mirror n μ l*mirror n j k-mirror n μ k*mirror n j l) •
      (gammaSpin j*gradient n μ*chargeSpin*(gammaSpin k)ᵀ)

private theorem mirror_symm (n : Four) (a b : Fin 4) : mirror n a b = mirror n b a := by
  unfold mirror
  simp only [eq_comm]
  ring

theorem angularT_eq_wick (n : Four) (l : Fin 4) :
    angularTPhysical n l=wickCurrent n l := by
  unfold angularTPhysical wickCurrent mix
  simp_rw [sub_smul, Finset.sum_sub_distrib]
  congr 1
  · simp_rw [Matrix.transpose_sum, Matrix.transpose_smul, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun μ _ => ?_
    rw [mirror_symm n μ l, mul_comm (mirror n l μ)]
  · simp_rw [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_smul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun μ _ => ?_
    rw [mirror_symm n j k, mirror_symm n μ l]

end
end ChargeCalibration

