import ChargeLimit.FermiGreen
import ChargeLimit.FermiFourier

/-! Per-component diagonal of the inverse squared operator. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Propagator

open Matrix
open Dispersion (Phase Momentum Unitary Anti wave angle phase scalar symbol Joint)
variable {N : ℕ+} {cut : Lattice N} {k l : Lattice N} {z : Phase} {i : Fin 4}

open Dispersion (plane)
variable {u : Component N → ℂ} {A : FieldOp N} {p q : Component N}

lemma times_column (A : FieldOp N) (cut : Lattice N) (p q : Component N) :
    (A * fourier cut) p q = (A *ᵥ (fourier cut).col q) p := rfl

lemma inverse_symbol (cut : Lattice N) (p q : Component N) :
    (green cut * star (green cut) * fourier cut) p q =
      ((eigen q.1)⁻¹ : ℝ) • fourier cut p q := by
  rw [times_column,green_action (column cut q)]
  rfl

lemma charge_sum (cut : Lattice N) (p : Component N) (k : Lattice N) :
    (∑ a : Fin 4 × Fin 3, (green cut * star (green cut) * fourier cut) p (k,a) *
      star (fourier cut p (k,a))) = ((eigen k)⁻¹ : ℝ) := by
  simp only [inverse_symbol,fourier,smul_mul_assoc,apply_ite star,star_zero,
    ite_mul,zero_mul,smul_ite,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [mul_comm,modulus,Complex.real_smul,mul_one]

theorem diagonal (cut : Lattice N) (p : Component N) :
    (green cut * star (green cut)) p p = (moment N : ℂ) := by
  have he := congrArg (fun M : FieldOp N => (green cut * star (green cut) * M) p p)
    (complete cut)
  rw [← Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.star_eq_conjTranspose (fourier cut),
    mul_smul_comm,Matrix.mul_one,Matrix.smul_apply,smul_eq_mul,
    mul_comm ((N.val:ℂ)^4)] at he
  simp only [Matrix.conjTranspose_apply,charge_sum] at he
  rw [moment,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_sum]
  exact (eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr N.pos.ne'))).mpr he.symm

end ChargeLimit.Propagator
