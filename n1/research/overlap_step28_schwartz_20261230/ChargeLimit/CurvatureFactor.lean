import ChargeLimit.CurvatureJet

/-! Interior quadratics are prime with positive rate. Their double-root
endpoint at one has rate zero, as does its linear factor. -/
noncomputable section
open Polynomial
namespace ChargeLimit.Curvature
open ScalarMass (quad quad_eval)
variable {p q g h : ℝ[X]} {x y z : ℝ}

def excess (x : ℝ) := (1-x)/x

lemma quad_constant (x : ℝ) : (quad x).coeff 0 = x := by
  rw [coeff_zero_eq_eval_zero,quad_eval]
  ring

theorem rate_quad (hx : x ≠ 0) : rate (quad x) = excess x := by
  have e₁ : (quad x).coeff 1 = 2*x := by
    simp [quad,coeff_X_pow]
  have e₂ : (quad x).coeff 2 = 1 := by
    simp [quad,coeff_X_pow]
  rw [rate,slope,e₁,e₂,quad_constant,excess]
  field_simp
  ring

theorem prime (hx : 0 < x) (ht : x < 1) : Prime (quad x) := by
  apply Irreducible.prime
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [ScalarMass.quad_degree]
    decide
  intro z
  rw [IsRoot,quad_eval]
  apply ne_of_gt
  nlinarith [sq_nonneg (z+x),mul_pos hx (sub_pos.mpr ht)]

def Safe (g : ℝ[X]) : Prop := ∀ p, p ∣ g → p.coeff 0 ≠ 0 → 0 ≤ rate p

lemma unit : Safe 1 := by
  intro p hd _
  obtain ⟨a,rfl⟩ := natDegree_eq_zero.mp
    (natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hd))
  exact (rate_const a).symm.le

lemma append (ha : Prime g) (hr : 0 ≤ rate g) (hh : Safe h) : Safe (g*h) := by
  rintro p ⟨b,hb⟩ hp
  rcases ha.dvd_or_dvd (show g ∣ p*b from ⟨h,hb.symm⟩) with h₁|h₂
  · obtain ⟨m,rfl⟩ := h₁
    rw [mul_assoc] at hb
    rw [constant, mul_ne_zero_iff] at hp
    rw [add hp.1 hp.2]
    exact add_nonneg hr (hh m ⟨b,mul_left_cancel₀ ha.ne_zero hb⟩ hp.2)
  obtain ⟨m,rfl⟩ := h₂
  rw [mul_left_comm p] at hb
  exact hh p ⟨m,mul_left_cancel₀ ha.ne_zero hb⟩ hp

lemma attach (hx : 0 < x) (ht : x ≤ 1) (hh : Safe h) : Safe (quad x*h) := by
  rcases ht.eq_or_lt with rfl|hl
  · have he : quad 1 = (X+C 1)*(X+C 1) := by
      simp only [quad,mul_one,map_ofNat,map_one]
      ring
    have hp := (irreducible_of_degree_eq_one (degree_X_add_C (1:ℝ))).prime
    have hr : 0 ≤ rate (X+C 1) := by simp [rate,slope,coeff_X,coeff_one]
    rw [he,mul_assoc]
    exact append hp hr (append hp hr hh)
  exact append (prime hx hl) (by
    rw [rate_quad hx.ne']
    exact div_nonneg (sub_nonneg.mpr hl.le) hx.le) hh

end ChargeLimit.Curvature
