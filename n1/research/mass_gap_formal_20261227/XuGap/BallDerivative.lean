import XuGap.BallOrbit

/-!
# Weak integration by parts and all powers of the energy
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D}
    [CompleteSpace H] (a : ObservationOrbit N)

def timeCommute (f : TimeTest) : TimeTest :=
  Complex.I • (SchwartzMap.pderivCLM ℂ (1:ℝ)) f

theorem ObservationOrbit.ibp (f : TimeTest) (x y : D) :
    ⟪(N x : H),a.average f y⟫_ℂ = ⟪(x : H),a.average f (N y)⟫_ℂ +
      ⟪(x : H),a.average (timeCommute f) y⟫_ℂ := by
  let d := (SchwartzMap.pderivCLM ℂ (1:ℝ)) f
  have g (t : ℝ) : HasDerivAt f (d t) t := f.differentiableAt.hasDerivAt
  have h₁ := a.scalar_int f (N x) y
  have h₂ := a.scalar_int f x (N y)
  have h₃ := a.scalar_int d x y
  have e (t : ℝ) : f t * (Complex.I * (⟪(N x : H),a.U t y⟫_ℂ - ⟪(x : H),a.U t (N y)⟫_ℂ)) =
      Complex.I * (f t * ⟪(N x : H),a.U t y⟫_ℂ - f t * ⟪(x : H),a.U t (N y)⟫_ℂ) := by ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable g (a.dif x y)
    (by simp only [Pi.mul_apply,Pi.mul_def,e]; exact (h₁.sub h₂).const_mul Complex.I)
    h₃ (a.scalar_int f x y)
  simp_rw [e] at h
  rw [integral_const_mul,integral_sub h₁ h₂] at h
  have e' (t : ℝ) : timeCommute f t * ⟪(x : H),a.U t y⟫_ℂ =
      Complex.I * (d t * ⟪(x : H),a.U t y⟫_ℂ) := by
    change Complex.I * d t * _ = _
    rw [mul_assoc]
  rw [a.weak,a.weak,a.weak]
  simp_rw [e']
  rw [integral_const_mul,← neg_eq_iff_eq_neg.mpr h,mul_neg,← mul_assoc,
    Complex.I_mul_I,neg_one_mul,neg_neg]
  abel

/-- This is the smooth domain expressed by the adjoint domains of N^j
on its common core. -/
def FullPowerDomain (N : Module.End ℂ D) : Prop :=
  ∀ v : H, (∀ j : ℕ, ∃ w : H, ∀ x : D, ⟪((N^j) x : H),v⟫_ℂ = ⟪(x : H),w⟫_ℂ) → v ∈ D

theorem ObservationOrbit.powers (j : ℕ) (f : TimeTest) (y : D) :
    ∃ w : H, ∀ x : D, ⟪((N^j) x : H),a.average f y⟫_ℂ = ⟪(x : H),w⟫_ℂ := by
  induction j generalizing f y with
  | zero => exact ⟨a.average f y,fun x => by simp⟩
  | succ j ih =>
    obtain ⟨w,h⟩ := ih f (N y)
    obtain ⟨u,k⟩ := ih (timeCommute f) y
    refine ⟨w+u,fun x => ?_⟩
    rw [pow_succ',Module.End.mul_apply,a.ibp,inner_add_right,h,k]

theorem ObservationOrbit.domain (a : ObservationOrbit N) (p : FullPowerDomain N)
    (f : TimeTest) (y : D) : a.average f y ∈ D :=
  p _ fun j => a.powers j f y

#print axioms XuGap.ObservationOrbit.ibp
#print axioms XuGap.ObservationOrbit.powers
#print axioms XuGap.ObservationOrbit.domain

end XuGap
