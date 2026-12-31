import ChargeLimit.MassCompression

/-! The comparison determinant is precisely the fourth power of
the massive lattice Pfaffian in the paper's own orientation. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor Contact
variable (cut : Lattice N) (U : GaugeField N)

theorem physical_gram (hu : Paper.Regular U) (m : ℝ) :
    gram m (C N * overlap cut U) = star (massive cut U m) * massive cut U m := by
  rw [gram,star_mul,Matrix.mul_assoc,← Matrix.mul_assoc (star (C N)),
    charge_unit,Matrix.one_mul]
  obtain ⟨V,hV,_,e⟩ := overlap_form cut U hu
  rw [massive,e]
  simp only [smul_add,star_add,star_smul,star_one,star_trivial,Matrix.mul_add,Matrix.add_mul,
    smul_mul_assoc,mul_smul_comm,Matrix.one_mul,Matrix.mul_one,hV]
  module

theorem physical_weight (hu : Paper.Regular U) (m : ℝ) :
    weight m (C N * overlap cut U) = ‖gluinoIntegral cut U m 0‖^4 := by
  rw [weight,physical_gram cut U hu,
    show star (massive cut U m) = (massive cut U m)ᴴ from rfl,
    Matrix.det_mul,Matrix.det_conjTranspose,norm_mul,norm_star,← gluino_sq cut U hu,norm_pow]
  ring

theorem vacuum_mono (hu : Paper.Regular U) {s m : ℝ} (hs : 0 ≤ s) (ht : s ≤ m) (hl : m ≤ 1) :
    ‖gluinoIntegral cut U s 0‖ ≤ ‖gluinoIntegral cut U m 0‖ := by
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (norm_nonneg _)
  rw [← physical_weight cut U hu,← physical_weight cut U hu]
  exact mass_mono hs ht hl (massless_bound cut U hu).2

end ChargeLimit.MassBound
