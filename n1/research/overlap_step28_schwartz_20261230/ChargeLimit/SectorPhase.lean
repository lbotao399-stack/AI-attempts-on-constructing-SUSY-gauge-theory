import ChargeLimit.ContactAnomaly

/-! Use the complete one-parameter identity before reducing the
index modulo four. Equality of all phases determines a complex
exponent, even without a prior index integrality assertion. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}

def phase (t : ℝ) (z : ℂ) := Complex.exp (I * (t:ℂ) * z)

lemma phase_zero (t : ℝ) : phase t 0 = 1 := by simp [phase]

lemma phase_add (t : ℝ) (z w : ℂ) : phase t (z+w) = phase t z * phase t w := by
  rw [phase,phase,phase,mul_add,Complex.exp_add]

lemma phase_deriv (z : ℂ) : HasDerivAt (fun t : ℝ => phase t z) (I*z) 0 := by
  simpa [phase] using! ((((hasDerivAt_id' (0:ℝ)).ofReal_comp).const_mul I).mul_const z).cexp

theorem phase_ext {z w : ℂ} (h : ∀ t, phase t z = phase t w) : z = w := by
  have he := phase_deriv z
  rw [show (fun t => phase t z) = fun t => phase t w from funext h] at he
  exact mul_left_cancel₀ I_ne_zero (he.unique (phase_deriv w))

lemma diagonal_spin (t : ℝ) : (siteRotation t : FieldOp N) =
    diagonal (fun p : Component N => phase t (chirality p)) := by
  rw [siteRotation,five_diagonal,← diagonal_smul]
  refine (Matrix.exp_diagonal _).trans (congrArg _ ?_)
  funext p
  refine (Pi.coe_exp _ p).trans ?_
  rw [← Complex.exp_eq_exp_ℂ]
  rfl

end ChargeLimit.Sector
