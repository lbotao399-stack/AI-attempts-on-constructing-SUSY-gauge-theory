import ChargeLimit.APFree

/-! Free polar radius, identical on every spin and color. -/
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

lemma grade_diag (cut : Lattice N) :
    Diagonal cut (grading N) (fun _ => spin gammaFive) := on_spin cut gammaFive

lemma radius_symbol (hu : Dispersion.Unitary z) :
    gammaFive * v z * h z = Dispersion.radius z • (1:Spin) := by
  rw [v,h,mul_smul_comm,smul_mul_assoc,mul_assoc,Dispersion.twisted,smul_smul,
    ← hu.radius_sq,sq,← mul_assoc,inv_mul_cancel₀ hu.pos.ne',one_mul]

lemma r_diag (cut : Lattice N) :
    Diagonal cut (R cut) (fun q => Dispersion.radius (frequency q) • (1:Block)) := by
  have hr := ((grade_diag cut).mul (v_diag cut)).mul (h_diag cut)
  have he (q : Lattice N) :
      spin gammaFive * spin (v (frequency q)) * spin (h (frequency q)) =
        Dispersion.radius (frequency q) • (1:Block) := by
    rw [spin_mul,spin_mul,radius_symbol (Propagator.circle q),spin,prod_scale,← spin_one]
    rfl
  simp only [he] at hr
  exact hr

def gap (z : Phase) := Dispersion.radius z + mass z

lemma gap_pos (p : Lattice N) : 0 < gap (frequency p) := by
  have hp := Propagator.eigen_pos p
  have hr := (Propagator.circle p).pos
  rw [Propagator.eigen,Dispersion.scalar] at hp
  rw [gap]
  field_simp at hp
  linarith

end ChargeLimit.Screening
