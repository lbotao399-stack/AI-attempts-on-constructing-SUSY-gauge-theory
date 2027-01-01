import ChargeLimit.FermiPhase
import ChargeLimit.ModePlane
import Paper.Positivity
import Paper.Block

/-! The Hermitian part of the physical overlap and its chiral conjugation, with the paper's factor of one half. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Propagator

open Matrix
open Dispersion (Phase Momentum Unitary Anti wave angle phase scalar symbol Joint)
variable {N : ℕ+} {cut : Lattice N} {k l : Lattice N} {z : Phase} {i : Fin 4}

open Dispersion (plane)
variable {u : Component N → ℂ} {A : FieldOp N} {p q : Component N}

abbrev flat (cut : Lattice N) := overlap cut (trivialField N)

lemma real_part (cut : Lattice N) :
    star (flat cut) * flat cut = (1/2:ℝ) • (flat cut + star (flat cut)) := by
  obtain ⟨V,hV,_,he⟩ := overlap_form cut _ trivial_regular
  rw [flat,he]
  simp only [smul_add,star_add,star_smul,star_one,star_trivial,Matrix.mul_add,Matrix.add_mul,
    smul_mul_assoc,mul_smul_comm,Matrix.one_mul,Matrix.mul_one,hV]
  module

lemma star_flat (cut : Lattice N) :
    star (flat cut) = onSpin gammaFive * flat cut * onSpin gammaFive := by
  have hg := (Matrix.isHermitian_iff_isSelfAdjoint.mp (five_hermitian (N:=N))).star_eq
  have hs : IsSelfAdjoint (cfc Real.sign (hermitianWilson cut (trivialField N))) :=
    IsSelfAdjoint.cfc
  simp only [flat,overlap,star_smul,star_trivial,star_add,star_mul,star_one,hs.star_eq,hg,
    mul_smul_comm,smul_mul_assoc,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,
    ← Matrix.mul_assoc,spin_mul,five_sq,spin_one,Matrix.one_mul]

end ChargeLimit.Propagator
