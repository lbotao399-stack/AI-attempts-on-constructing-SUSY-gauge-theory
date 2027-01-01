import ChargeLimit.ModeScalar
import ChargeLimit.ModeSeam

/-! Antiperiodic momenta, uniform in the position of each boundary. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Dispersion

variable {N : ℕ+} {cut : Lattice N} {z : Phase} {u : Component N → ℂ} {i : Fin 4}

def phase (p : Momentum) : Phase := fun i => Complex.exp (p i * Complex.I)
def level (l : Fin 4 → ℤ) : Momentum := fun i => (2 * l i + 1 : ℝ) * Real.pi
def angle (N : ℕ+) (l : Fin 4 → ℤ) : Momentum := (N.val : ℝ)⁻¹ • level l

lemma phase_unitary (p : Momentum) : Unitary (phase p) := by
  intro i
  rw [phase,Complex.star_def,← Complex.exp_conj,← Complex.exp_add]
  simp

lemma real_phase (p : Momentum) (i : Fin 4) : decrement (phase p) i = 1 - Real.cos (p i) :=
  congrArg (1-·) (Complex.exp_ofReal_mul_I_re (p i))

lemma sine_phase (p : Momentum) (i : Fin 4) : sine (phase p) i = Real.sin (p i) :=
  Complex.exp_ofReal_mul_I_im (p i)

theorem antiperiodic (N : ℕ+) (l : Fin 4 → ℤ) : Anti N (phase (angle N l)) := by
  intro i
  have hn : (N.val : ℂ) ≠ 0 := by exact_mod_cast N.pos.ne'
  simp only [phase,angle,level,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_add,Complex.ofReal_ofNat,
    Complex.ofReal_intCast,Complex.ofReal_one,← Complex.exp_nat_mul]
  rw [show (N.val : ℂ) * ((N.val : ℂ)⁻¹ * ((2 * (l i : ℂ) + 1) * Real.pi) * Complex.I) =
      (l i : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by field_simp,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,Complex.exp_pi_mul_I,one_mul]

end ChargeLimit.Dispersion
