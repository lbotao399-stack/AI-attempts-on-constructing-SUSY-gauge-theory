import ChargeLimit.MinorWords

/-! Insert an additive scalar source in the physical Gaussian.
All coefficients are values of fixed powers in the unperturbed algebra. -/
noncomputable section
open Paper Polynomial
namespace ChargeLimit.ScalarMass
variable {p g h : ℝ[X]} {x y z : ℝ} {q j : ℕ}

variable {N : ℕ+} {A : FieldOp N} {cut : Lattice N} {V : GaugeField N}

def scalar (N : ℕ+) := form (Contact.C N)

def moment (N : ℕ+) (j : ℕ) := (j.factorial:ℂ)⁻¹ • (scalar N)^j

def terms (N : ℕ+) := Finset.range (Fintype.card (Component N) + 1)

lemma moment_zero (N : ℕ+) : moment N 0 = 1 := by simp [moment]

lemma outside (N : ℕ+) (j : ℕ) (h : j ∉ terms N) : moment N j = 0 := by
  have hc : Fintype.card (Component N) + 1 ≤ j := by simpa [terms] using h
  rw [moment,scalar,pow_eq_zero_of_le hc (power_zero (form_body _)),smul_zero]

lemma scale_form (z : ℂ) (A : FieldOp N) : form (z • A) = z • form A := by
  simp only [form,Matrix.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum]
  rw [smul_comm]

lemma source_sum (A : FieldOp N) (z : ℂ) :
    gaussian (A + z • Contact.C N) =
      ∑ j ∈ terms N, z^j • (gaussian A * moment N j) := by
  change grassExp (form _) = _
  rw [form_add,Paper.exp_add (form_even _) (form_even _) (form_body _) (form_body _),scale_form]
  unfold grassExp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [_root_.smul_pow,moment,mul_smul_comm,mul_smul_comm,mul_smul_comm,smul_comm _ (z^j)]
  rfl

theorem source_value (A : FieldOp N) (z : ℂ) :
    berezin (gaussian (A + z • Contact.C N)) / massIntegral N =
      ∑ j ∈ terms N, Minor.value A (moment N j) * z^j := by
  rw [source_sum,map_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_eq_mul,Minor.value,mul_div_assoc,mul_comm]

end ChargeLimit.ScalarMass
