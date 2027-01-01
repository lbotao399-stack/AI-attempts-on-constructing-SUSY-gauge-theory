import ChargeLimit.APRadius

/-! Solution of the first polar equation and the one-link overlap vertex. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
open Propagator (fourier frequency momentum)
variable {N : ℕ+} {cut k l p q : Lattice N} {i j : Fin 4}
open Dispersion (Spin Phase Momentum)
open scoped Kronecker
open Dispersion (mass sine symbol energy)
variable {z w : Phase}
variable {B C X Y F G : FieldOp N}

def grade (B : Block) := spin gammaFive * B

def crossing (z w : Phase) (B : Block) :=
  (Dispersion.radius z + Dispersion.radius w)⁻¹ •
    (grade B * spin (h w) + spin (h z) * grade B)

def vertex (z w : Phase) (B : Block) :=
  (2 * Dispersion.radius w)⁻¹ • (B - spin (v z) * crossing z w B)

lemma Equations.crossing (e : Equations cut B C X Y F G) (p q : Lattice N) :
    slice cut X p q =
      Screening.crossing (frequency p) (frequency q) (slice cut B p q) := by
  have he := congrArg (fun M => slice cut M p q) e.first
  simp only [s_add,(r_diag cut).left_mul,(r_diag cut).right_mul,
    (h_diag cut).left_mul,(h_diag cut).right_mul,(grade_diag cut).left_mul,
    smul_mul_assoc,mul_smul_comm,Matrix.one_mul,Matrix.mul_one] at he
  have hp := (Propagator.circle p).pos
  have hq := (Propagator.circle q).pos
  rw [Screening.crossing,eq_inv_smul_iff₀ (by positivity),add_smul,add_comm]
  exact he

lemma Equations.vertex_eq (e : Equations cut B C X Y F G) (p q : Lattice N) :
    slice cut F p q = Screening.vertex (frequency p) (frequency q) (slice cut B p q) := by
  have he := congrArg (fun M => slice cut M p q) e.vertex
  simp only [s_add,(r_diag cut).right_mul,(v_diag cut).left_mul,
    e.crossing,s_scale,smul_mul_assoc,mul_smul_comm,Matrix.mul_one,smul_smul] at he
  have hq := (Propagator.circle q).pos
  rw [Screening.vertex,eq_inv_smul_iff₀ (by positivity),eq_sub_iff_add_eq]
  exact he

end ChargeLimit.Screening
