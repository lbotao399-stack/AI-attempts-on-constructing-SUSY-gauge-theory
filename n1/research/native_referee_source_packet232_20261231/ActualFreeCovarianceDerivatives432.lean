import ActualFreeWickKernelBind432
import FreeGaussianSmooth
import ChargeCalibration.WickCurrent

/-! Exact physical derivatives of the actual rational Green kernel.
Use the same R4 coordinate complex covariance as pointRaw, not a
standalone unit-sphere numerical tensor. Source replay pending. -/
namespace ChargeCalibration
open LatticeGap LatticeDag.FieldNodes LinearJets.RadialGaussian
open XuGap.ActualFiniteSU2OverlapU01
open scoped ContDiff BigOperators Matrix
noncomputable section

def oldLine (x : R4) (μ : Fin 4) (t : ℝ) : R4 := x+t • Pi.single μ 1

theorem normSq_oldLine (x : R4) (μ : Fin 4) (t : ℝ) :
    normSq (oldLine x μ t)=normSq x + 2*t*x μ+t^2 := by
  classical
  unfold normSq oldLine
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_add]
  simp [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,Pi.single_apply]
  ring

theorem oldLine_deriv (x : R4) (μ : Fin 4) :
    HasDerivAt (oldLine x μ) (Pi.single μ 1) 0 := by
  simpa [oldLine] using (hasDerivAt_const (0:ℝ) x).add
    ((hasDerivAt_id' (0:ℝ)).smul_const (Pi.single μ (1:ℝ)))

theorem partial_eq_oldLine {f : R4→ℂ} (x : R4) (μ : Fin 4)
    (hf : DifferentiableAt ℝ f x) :
    partial μ f x=deriv (fun t=>f (oldLine x μ t)) 0 := by
  have h := hf.hasFDerivAt.comp_hasDerivAt (f:=oldLine x μ) 0 (oldLine_deriv x μ)
  simpa [oldLine,partial] using h.deriv.symm

theorem normSq_oldLine_deriv (x : R4) (μ : Fin 4) :
    HasDerivAt (fun t=>normSq (oldLine x μ t)) (2*x μ) 0 := by
  simp_rw [normSq_oldLine]
  convert (hasDerivAt_const (0:ℝ) (normSq x)).add
    (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const (x μ)).add
      ((hasDerivAt_id' (0:ℝ)).pow 2) using 1 <;> ring

theorem coord_oldLine_deriv (x : R4) (μ ν : Fin 4) :
    HasDerivAt (fun t=>(oldLine x μ t) ν) (if μ=ν then 1 else 0) 0 := by
  by_cases h : μ=ν
  · subst ν
    simpa [oldLine,Pi.single_apply] using (hasDerivAt_const (0:ℝ) (x μ)).add (hasDerivAt_id' 0)
  · simpa [oldLine,Pi.single_apply,h,Ne.symm h] using hasDerivAt_const (0:ℝ) (x ν)

theorem scalar_first (x : R4) (hx : normSq x≠0) (μ : Fin 4) :
    partial μ scalar x = -2*κ*(x μ:ℂ)/(normSq x:ℂ)^2 := by
  have hxn : x≠0 := by intro h; subst x; simp [normSq] at hx
  have hf : DifferentiableAt ℝ scalar x :=
    (scalar_smooth.contDiffAt (nz_open.mem_nhds hxn)).differentiableAt (by simp)
  rw [partial_eq_oldLine x μ hf]
  have hr := (normSq_oldLine_deriv x μ).ofReal_comp
  have h := hr.inv (Complex.ofReal_ne_zero.mpr (by simpa [oldLine] using hx))
  have hs := h.const_mul κ
  unfold scalar
  simp only [div_eq_mul_inv]
  rw [hs.deriv]
  simp [oldLine]
  ring

/-- Second and third derivatives follow by the same actual
line differentiation, using equality of the previous formula in
a neighborhood avoiding the origin. -/
def greenHessian (x : R4) (μ ν : Fin 4) : ℂ :=
  -2*κ*δ μ ν/(normSq x:ℂ)^2+
    8*κ*(x μ:ℂ)*(x ν:ℂ)/(normSq x:ℂ)^3

theorem scalar_second (x : R4) (hx : normSq x≠0) (μ ν : Fin 4) :
    partial μ (partial ν scalar) x = greenHessian x μ ν := by
  have hxn : x≠0 := by intro h; subst x; simp [normSq] at hx
  have hop : IsOpen {x:R4|normSq x≠0} := isOpen_ne_fun normSq_smooth.continuous continuous_const
  have hs := partial_smooth ν scalar_smooth
  rw [partial_eq_oldLine x μ ((hs.contDiffAt (nz_open.mem_nhds hxn)).differentiableAt (by simp))]
  have he : (fun t => partial ν scalar (oldLine x μ t)) =ᶠ[𝓝 0]
      (fun t => -2*κ*((oldLine x μ t) ν:ℂ)/(normSq (oldLine x μ t):ℂ)^2) := by
    have hline : Continuous (oldLine x μ) := by unfold oldLine; fun_prop
    have h := hline.tendsto 0 (hop.mem_nhds (by simpa [oldLine] using hx))
    exact h.mono fun t ht => scalar_first _ ht _
  rw [he.deriv_eq]
  have h1 := (coord_oldLine_deriv x μ ν).ofReal_comp
  have h2 := ((normSq_oldLine_deriv x μ).ofReal_comp).pow 2
  have h := (h1.const_mul (-2*κ)).div h2 (by simpa [oldLine] using pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx))
  rw [h.deriv]
  simp [greenHessian,oldLine,δ]
  field_simp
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

#print axioms ChargeCalibration.scalar_first
#print axioms ChargeCalibration.scalar_second

namespace ChargeCalibration
open LatticeGap LatticeDag.FieldNodes LinearJets.RadialGaussian
open XuGap.ActualFiniteSU2OverlapU01
open scoped ContDiff BigOperators Matrix
noncomputable section

theorem scalar_third (x : R4) (hx : normSq x≠0) (μ ν ρ : Fin 4) :
    partial μ (partial ν (partial ρ scalar)) x=greenThird x μ ν ρ := by
  have hxn : x≠0 := by intro h; subst x; simp [normSq] at hx
  have hop : IsOpen {x:R4|normSq x≠0} := isOpen_ne_fun normSq_smooth.continuous continuous_const
  have hs := partial_smooth ν (partial_smooth ρ scalar_smooth)
  rw [partial_eq_oldLine x μ ((hs.contDiffAt (nz_open.mem_nhds hxn)).differentiableAt (by simp))]
  have hline : Continuous (oldLine x μ) := by unfold oldLine; fun_prop
  have he : (fun t=>partial ν (partial ρ scalar) (oldLine x μ t)) =ᶠ[𝓝 0]
    (fun t=>greenHessian (oldLine x μ t) ν ρ) := by
    have h := hline.tendsto 0 (hop.mem_nhds (by simpa [oldLine] using hx))
    exact h.mono fun t ht => scalar_second _ ht _ _
  rw [he.deriv_eq]
  have hn := (normSq_oldLine_deriv x μ).ofReal_comp
  have hν := (coord_oldLine_deriv x μ ν).ofReal_comp
  have hρ := (coord_oldLine_deriv x μ ρ).ofReal_comp
  have hn2 := hn.pow 2
  have hn3 := hn.pow 3
  have hd2 : ((normSq (oldLine x μ 0):ℂ)^2)≠0 := by
    simpa [oldLine] using pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx)
  have hd3 : ((normSq (oldLine x μ 0):ℂ)^3)≠0 := by
    simpa [oldLine] using pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hx)
  have h1 := (hasDerivAt_const (0:ℝ) (-2*κ*δ ν ρ)).div hn2 hd2
  have h2 := (hν.mul hρ).const_mul (8*κ)
  have h := h1.add (h2.div hn3 hd3)
  unfold greenHessian
  simp only [mul_assoc]
  rw [h.deriv]
  unfold greenThird δ
  simp [oldLine]
  field_simp
  ring

theorem spinor_first (x : R4) (hx : normSq x≠0) (μ α β : Fin 4) :
    partial μ (spinorKernel α β) x=spinorFirst x μ α β := by
  have hxn : x≠0 := by intro h; subst x; simp [normSq] at hx
  have hs := spinor_smooth α β
  rw [partial_eq_oldLine x μ ((hs.contDiffAt (nz_open.mem_nhds hxn)).differentiableAt (by simp))]
  have hn := ((normSq_oldLine_deriv x μ).ofReal_comp).pow 2
  have hsum : HasDerivAt
    (fun t=>∑ ν : Fin 4,∑ γ : Fin 4,((oldLine x μ t) ν:ℂ)*gammaSpin ν α γ*oldCinv γ β)
    (∑ ν : Fin 4,∑ γ : Fin 4,((if μ=ν then 1 else 0:ℝ):ℂ)*gammaSpin ν α γ*oldCinv γ β) 0 := by
    apply HasDerivAt.sum
    intro ν _
    apply HasDerivAt.sum
    intro γ _
    exact (((coord_oldLine_deriv x μ ν).ofReal_comp).mul_const _).mul_const _
  have h := (hsum.const_mul (-κ)).div hn
    (by simpa [oldLine] using pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx))
  unfold spinorKernel
  rw [h.deriv]
  unfold spinorFirst
  simp [oldLine,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  field_simp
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
    partial μ (curvatureKernel ρ σ τ υ) x=curvatureFirst x μ ρ σ τ υ := by
  have hxn : x≠0 := by intro h; subst x; simp [normSq] at hx
  have d (a b : Fin 4) : DifferentiableAt ℝ (partial a (partial b scalar)) x :=
    ((partial_smooth a (partial_smooth b scalar_smooth)).contDiffAt
      (nz_open.mem_nhds hxn)).differentiableAt (by simp)
  unfold curvatureKernel partial curvatureFirst
  simp_rw [fderiv_neg,fderiv_add,fderiv_sub,fderiv_const_mul,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  simp_rw [← partial,scalar_third x hx]

end
end ChargeCalibration

#print axioms ChargeCalibration.scalar_third
#print axioms ChargeCalibration.spinor_first
#print axioms ChargeCalibration.curvature_hessian
#print axioms ChargeCalibration.curvature_first

namespace ChargeCalibration
open LatticeGap LatticeDag.FieldNodes LinearJets.RadialGaussian
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section

theorem curvature_maxwell_row (x : R4) (hx : normSq x≠0) (σ τ υ : Fin 4) :
    ∑ μ : Fin 4, curvatureFirst x μ μ σ τ υ=0 := by
  have h : (normSq x:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hx
  fin_cases σ <;> fin_cases τ <;> fin_cases υ <;>
    simp [curvatureFirst,greenThird,δ,Fin.sum_univ_four] <;>
    field_simp [h] <;> simp [normSq,Fin.sum_univ_four] <;> ring

theorem curvature_bianchi_row (x : R4) (hx : normSq x≠0) (a b c τ υ : Fin 4) :
    curvatureFirst x a b c τ υ + curvatureFirst x b c a τ υ+
      curvatureFirst x c a b τ υ=0 := by
  unfold curvatureFirst greenThird
  simp only [δ]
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
  fin_cases μ <;> fin_cases j <;> fin_cases l <;> fin_cases k <;>
    simp [greenHessian,δ,mirror,oldNormal,hq] <;>
    push_cast <;> field_simp [hr] <;> ring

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
  unfold spinorFirst gradient slash
  rw [oldCinv_eq_charge_inverse]
  simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.sub_apply,Matrix.smul_apply,
    Finset.sum_mul,Matrix.sum_apply,Matrix.mul_apply,Matrix.neg_apply,smul_eq_mul,
    oldNormal,hq]
  simp [Fin.sum_univ_four]
  push_cast
  field_simp [hr]
  ring

/-- Finite T-pair derivative algebra at arbitrary n. This is the
exact expansion of the physical covariance contraction, before
using n²=1 to evaluate the companion WickCurrent theorem. -/
def angularTPhysical (n : Four) (l : Fin 4) : Dirac :=
  ∑ μ : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
    (mirror n μ l*mirror n j k-mirror n μ k*mirror n j l) •
      (gammaSpin j*gradient n μ*chargeSpin*(gammaSpin k)ᵀ)

theorem angularT_eq_wick (n : Four) (l : Fin 4) :
    angularTPhysical n l=wickCurrent n l := by
  ext a b
  simp only [angularTPhysical,wickCurrent,mix,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.mul_apply,Matrix.transpose_apply,smul_eq_mul,Fin.sum_univ_four]
  ring

end
end ChargeCalibration

#print axioms ChargeCalibration.curvature_maxwell_row
#print axioms ChargeCalibration.curvature_mirror
#print axioms ChargeCalibration.spinor_gradient
#print axioms ChargeCalibration.angularT_eq_wick
