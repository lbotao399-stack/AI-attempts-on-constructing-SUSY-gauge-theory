import FormConstants

/-! Scalar bounds at variable magnetic strength. The small-angle inequalities
are homogeneous in θ, so weakening them never adds a fixed error at large N. -/
set_option autoImplicit false
noncomputable section
open Real
namespace Actual1655.EvenFlux

def thetaQ (θ : ℝ) : ℂ := Complex.exp (-(θ:ℂ)*Complex.I)
def thetaTan (θ : ℝ) : ℝ := Real.sin (θ/2) / Real.cos (θ/2)
def thetaA (θ : ℝ) : ℝ := 2*thetaTan θ
def thetaB (θ : ℝ) : ℝ := 2*(thetaA θ*(1+thetaTan θ)+(1-Real.cos θ))

theorem theta_unit (θ : ℝ) : star (thetaQ θ) * thetaQ θ = 1 := by
  simp [thetaQ,← Complex.exp_conj,← Complex.exp_add]

theorem theta_half_cos (θ : ℝ) (hp : 0 < θ) (hu : θ ≤ 16/1000) :
    (9999:ℝ)/10000 < cos (θ/2) := by
  have k : θ/2 ≤ π/8 := by linarith [cartan_pi_range.1]
  have c := eighth_cos_bound.trans_le (Real.cos_le_cos_of_nonneg_of_le_pi
    (by linarith) (by linarith [Real.pi_pos]) k)
  obtain ⟨h,d⟩ := chord_sine (θ/2) (by linarith) (by linarith [cartan_pi_range.1])
  have pos : 0 ≤ sin (θ/2) := le_trans (mul_nonneg (by linarith) (by linarith)) h
  nlinarith [Real.sin_sq_add_cos_sq (θ/2)]

theorem thetaA_bounds (θ : ℝ) (hp : 0 < θ) (hu : θ ≤ 16/1000) :
    θ ≤ thetaA θ ∧ thetaA θ ≤ 1001/1000*θ := by
  obtain ⟨lo,hi⟩ := chord_sine (θ/2) (by linarith) (by linarith [cartan_pi_range.1])
  have c := theta_half_cos θ hp hu
  have pos : 0 < cos (θ/2) := by linarith
  rw [thetaA,thetaTan,← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ pos).mpr
    nlinarith
  apply (div_le_iff₀ pos).mpr
  nlinarith

theorem thetaB_bound (θ : ℝ) (hp : 0 < θ) (hu : θ ≤ 16/1000) :
    thetaB θ ≤ 51/25*θ := by
  obtain ⟨lo,hi⟩ := chord_sine (θ/2) (by linarith) (by linarith [cartan_pi_range.1])
  have pos : 0 ≤ sin (θ/2) :=
    le_trans (mul_nonneg (by linarith) (by linarith [theta_half_cos θ hp hu])) lo
  have cs := Real.cos_two_mul_eq_one_sub (θ/2)
  rw [show 2*(θ/2)=θ by ring] at cs
  obtain ⟨u,v⟩ := thetaA_bounds θ hp hu
  rw [thetaB,show thetaTan θ = thetaA θ/2 by unfold thetaA; ring,cs]
  have sk := (sq_le_sq₀ pos (show 0 ≤ θ/2 by linarith)).mpr hi
  have ak := (sq_le_sq₀ (show 0 ≤ thetaA θ by linarith)
    (show (0:ℝ) ≤ 1001/1000*θ by linarith)).mpr v
  nlinarith

#print axioms theta_unit
#print axioms theta_half_cos
#print axioms thetaA_bounds
#print axioms thetaB_bound
end Actual1655.EvenFlux
