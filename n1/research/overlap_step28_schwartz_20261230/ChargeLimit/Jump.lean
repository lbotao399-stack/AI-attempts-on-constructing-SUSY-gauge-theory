import ChargeLimit.Continuation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-! The difference between the two half-plane values, after an
explicit change of scale. This argument does not assume that either
boundary value on the real axis exists. -/
noncomputable section
open MeasureTheory Complex Filter
open scoped Topology
namespace ChargeLimit.Spectrum

lemma reciprocal (u : ℝ) :
    ((u:ℂ)-I)⁻¹ - ((u:ℂ)+I)⁻¹ = 2*I*↑((1+u^2)⁻¹ : ℝ) := by
  have hm : (u:ℂ)-I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have hp : (u:ℂ)+I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have he : ((u:ℂ)-I)*((u:ℂ)+I) = 1 + (u:ℂ)^2 := by
    rw [mul_comm,← sq_sub_sq,I_sq,sub_neg_eq_add,add_comm]
  rw [inv_sub_inv hm hp,he,ofReal_inv,ofReal_add,ofReal_one,ofReal_pow]
  rw [show (u:ℂ)+I-(u-I) = 2*I by ring,div_eq_mul_inv]

def jump (g : ℝ → ℂ) (x ε : ℝ) (t : ℝ) :=
  g t / ((t:ℂ)-(x+ε*I)) - g t / ((t:ℂ)-(x-ε*I))

lemma jump_affine (g : ℝ → ℂ) (x u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (ε:ℂ) * jump g x ε (x+ε*u) =
      2*I * (((1+u^2)⁻¹ : ℝ) • g (x+ε*u)) := by
  have he : (ε:ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  rw [jump,ofReal_add,ofReal_mul,show (x:ℂ)+ε*u-(x+ε*I) = ε*((u:ℂ)-I) by ring,
    show (x:ℂ)+ε*u-(x-ε*I) = ε*((u:ℂ)+I) by ring,div_eq_mul_inv,div_eq_mul_inv,
    mul_inv,mul_inv,Complex.real_smul]
  calc
    _ = (ε:ℂ) * (ε:ℂ)⁻¹ * (((u:ℂ)-I)⁻¹ - ((u:ℂ)+I)⁻¹) * g (x+ε*u) := by ring
    _ = _ := by rw [mul_inv_cancel₀ he,one_mul,reciprocal]; ring

lemma jump_zero {g : ℝ → ℂ} (hc : Continuous g) (hi : Integrable g)
    (h : ∀ z : ℂ, z.im ≠ 0 → cauchy g z = 0) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ u : ℝ, ((1+u^2)⁻¹ : ℝ) • g (x+ε*u)) = 0 := by
  have hp : ((x:ℂ)+ε*I).im ≠ 0 := by simpa using hε.ne'
  have hm : ((x:ℂ)-ε*I).im ≠ 0 := by simpa using hε.ne'
  have he : (∫ t : ℝ, jump g x ε t) = 0 := by
    unfold jump
    rw [integral_sub (quotient_integrable hc hi (abs_pos.mpr hp) (gap_of_nonreal g _))
      (quotient_integrable hc hi (abs_pos.mpr hm) (gap_of_nonreal g _))]
    exact (congrArg₂ (· - ·) (h _ hp) (h _ hm)).trans (sub_zero _)
  have hz : (∫ u : ℝ, (ε:ℂ) * jump g x ε (x+ε*u)) = 0 := by
    rw [integral_const_mul,Measure.integral_comp_mul_left (fun y => jump g x ε (x+y)) ε,
      integral_add_left_eq_self (jump g x ε) x,he,smul_zero,mul_zero]
  simp_rw [jump_affine g x _ hε] at hz
  rw [integral_const_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)

end ChargeLimit.Spectrum
