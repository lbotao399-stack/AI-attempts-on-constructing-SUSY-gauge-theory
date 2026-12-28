import LocalBounds.FieldBoost
/-! The two real diagonal directions give the holomorphic part of the
infinitesimal spin action. The conjugate derivative is cancelled at probe
level, with no topology or differentiability postulate on point fields. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {z : Z} {t : ℝ}

variable {V I : Type} [AddCommGroup V] [Module ℂ V]
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {n : ℕ} {P : Separated I V}

def Compose.leftHalf (i : Fin 2) : ℂ := if i = 0 then 1/2 else -(1/2)

theorem Compose.left_half_nonzero (i : Fin 2) : leftHalf i ≠ 0 := by
  unfold leftHalf
  split <;> norm_num

def Compose.complexAxis (u : ℂ) : SL2 :=
  ⟨!![Complex.exp (u/2),0;0,Complex.exp (-(u/2))],by
    simp [Matrix.det_fin_two,← Complex.exp_add]⟩

def Compose.axisPair (u : ℂ) (y : Z) : Z :=
  (Complex.exp (u/2)*y.1,Complex.exp (-(u/2))*y.2)

theorem Compose.complex_axis_zero : complexAxis 0 = 1 := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [complexAxis,Matrix.one_apply]

theorem Compose.complex_axis_dotted (u : ℂ) (y : Z) :
    dottedImage (complexAxis u) y = axisPair (conj u) y := by
  simp [dottedImage,pullSpinor,spinTranspose,spinorProduct,Complex.star_def,
    complexAxis,axisPair,← Complex.exp_conj,map_ofNat]

theorem Compose.axis_pair_diff (y : Z) :
    DifferentiableAt ℂ (fun u => axisPair u y) 0 := by
  have h := (differentiableAt_id (𝕜 := ℂ) (x := (0:ℂ))).div_const 2
  exact (h.cexp.mul_const y.1).prodMk (h.neg.cexp.mul_const y.2)

def Compose.leftPart (f : ℂ → ℂ) : ℂ :=
  (deriv (fun t : ℝ => f t) 0 - Complex.I * deriv (fun t : ℝ => f (Complex.I*t)) 0) / 2

theorem Compose.axis_line_derivative {f : ℂ → ℂ} (df : DifferentiableAt ℂ f 0) (a d : ℂ) :
    HasDerivAt (fun t : ℝ => Complex.exp (a*(d*t)) * f (conj (d*t)))
      (a*d*f 0 + deriv f 0 * conj d) 0 := by
  have r : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using
      (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ)))
  have p : HasDerivAt f (deriv f 0) (conj d * ((0:ℝ):ℂ)) := by
    simpa using df.hasDerivAt
  have e := ((r.const_mul d).const_mul a).cexp
  have b := p.comp (h := fun t : ℝ => conj d * (t:ℂ)) 0 (r.const_mul (conj d))
  simpa [Function.comp_def] using e.mul b

theorem Compose.axis_left_part {f h : ℂ → ℂ} {a : ℂ} (df : DifferentiableAt ℂ f 0)
    (e : ∀ u, h u = Complex.exp (a*u) * f (conj u)) :
    leftPart h = a * h 0 := by
  have r := (axis_line_derivative df a 1).deriv
  simp only [one_mul,mul_one,map_one] at r
  rw [funext e,leftPart,r,(axis_line_derivative df a Complex.I).deriv,Complex.conj_I]
  simp only [mul_zero,Complex.exp_zero,one_mul,map_zero]
  linear_combination -(a * f 0 - deriv f 0) / 2 * Complex.I_mul_I

variable {E W J : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]
    {R₀ : RotationFields V} {A' : RotationTests E} {φ : E →ₗ[ℂ] V →ₗ[ℂ] W}
    {shell : RotationShell R₀ A' φ J}

def Compose.shellAxis (A : SL2 →* (V ≃ₗ[ℂ] V)) (shell : RotationShell R₀ A' φ J) : Prop :=
  ∀ x j, shell.eval (shell.rotation x) j =
    leftPart (fun u => shell.eval (A (complexAxis u) x) j)

theorem Compose.shell_axis_read (h : shellAxis A shell) (x : V) (i : Fin 2)
    (factor : ∀ L : V →ₗ[ℂ] ℂ, ∃ f : ℂ → ℂ, DifferentiableAt ℂ f 0 ∧
      ∀ u, L (A (complexAxis u) x) = Complex.exp (leftHalf i * u) * f (conj u)) :
    shell.rotation x = leftHalf i • x := by
  apply shell.separates
  funext j
  obtain ⟨f,df,a⟩ := factor ((LinearMap.proj j).comp shell.eval)
  have eq := axis_left_part df a
  simp only [LinearMap.comp_apply,LinearMap.proj_apply,complex_axis_zero,map_one] at eq
  rw [h,eq,map_smul,Pi.smul_apply,smul_eq_mul]
  rfl

#print axioms XuGap.Compose.left_half_nonzero
#print axioms XuGap.Compose.complex_axis_zero
#print axioms XuGap.Compose.complex_axis_dotted
#print axioms XuGap.Compose.axis_pair_diff
#print axioms XuGap.Compose.axis_line_derivative
#print axioms XuGap.Compose.axis_left_part
#print axioms XuGap.Compose.shell_axis_read
end XuGap
