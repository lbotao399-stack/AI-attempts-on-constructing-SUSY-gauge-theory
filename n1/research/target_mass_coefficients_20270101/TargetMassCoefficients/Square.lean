import TargetMassCoefficients.Parts

/-! The complementary direction removes the first variation without inverting the massless matrix. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem cross_zero (A H X Y : Matrix ι ι ℂ) (hc : Hᴴ * A + Aᴴ * H = 0) :
    (H * X)ᴴ * (A * Y) + (A * X)ᴴ * (H * Y) = 0 := by
  have t := congrArg (fun D => Xᴴ * D * Y) hc
  simpa only [mul_add, add_mul, Matrix.conjTranspose_mul, mul_assoc, mul_zero, zero_mul] using t

theorem complete (A H X : Matrix ι ι ℂ) (hu : Aᴴ * A + Hᴴ * H = 1) :
    (A * X)ᴴ * (A * X) + (H * X)ᴴ * (H * X) = Xᴴ * X := by
  have t := congrArg (fun D => Xᴴ * D * X) hu
  simpa only [mul_add, add_mul, Matrix.conjTranspose_mul, mul_assoc, mul_one, one_mul] using t

/-- Both traces are taken before the gauge integral. -/
theorem direction_square {A H X Y : Matrix ι ι ℂ} {p q r : ℂ}
    (hc : Hᴴ * A + Aᴴ * H = 0) (e : A * X = (-p) • (1 : Matrix ι ι ℂ))
    (d : A * Y + H * X = (-q) • (1 : Matrix ι ι ℂ))
    (t : trace (H * X) = -2 * q) (u : trace (H * Y) = -4 * r) :
    trace ((H * X)ᴴ * (H * X)) = 2 * star q * q + 4 * star p * r := by
  have k := congrArg Matrix.trace (cross_zero A H X Y hc)
  rw [e, eq_sub_of_add_eq d, mul_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    smul_mul_assoc, one_mul, mul_smul_comm, mul_one, trace_add, trace_sub, trace_smul,
    trace_smul, trace_conjTranspose, t, u, trace_zero] at k
  simp only [smul_eq_mul, star_neg, star_mul', star_ofNat] at k
  linear_combination -k

theorem pair_square {A H X Y : Matrix ι ι ℂ} {p q r : ℂ}
    (hu : Aᴴ * A + Hᴴ * H = 1)
    (hc : Hᴴ * A + Aᴴ * H = 0) (e : A * X = (-p) • (1 : Matrix ι ι ℂ))
    (d : A * Y + H * X = (-q) • (1 : Matrix ι ι ℂ))
    (t : trace (H * X) = -2 * q) (u : trace (H * Y) = -4 * r) :
    trace (Xᴴ * X) =
      Fintype.card ι * star p * p + 2 * star q * q + 4 * star p * r := by
  rw [← complete A H X hu, trace_add, direction_square hc e d t u, e]
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_mul_assoc, one_mul,
    trace_smul, trace_smul, trace_one, star_neg, smul_eq_mul, smul_eq_mul]
  ring

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.cross_zero
#print axioms TargetMassCoefficients.complete
#print axioms TargetMassCoefficients.direction_square
#print axioms TargetMassCoefficients.pair_square
