import ChargeLimit.FermiStar
import ChargeLimit.FermiWeight

/-! Exact free singular-value symbol for the actual overlap. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Propagator

open Matrix
open Dispersion (Phase Momentum Unitary Anti wave angle phase scalar symbol Joint)
variable {N : ℕ+} {cut : Lattice N} {k l : Lattice N} {z : Phase} {i : Fin 4}

open Dispersion (plane)
variable {u : Component N → ℂ} {A : FieldOp N} {p q : Component N}

lemma normal (cut : Lattice N) : flat cut * star (flat cut) = star (flat cut) * flat cut := by
  obtain ⟨V,hV,hV',he⟩ := overlap_form cut _ trivial_regular
  rw [flat,he]
  simp only [smul_add,star_add,star_smul,star_one,star_trivial,Matrix.mul_add,Matrix.add_mul,
    smul_mul_assoc,mul_smul_comm,Matrix.one_mul,Matrix.mul_one,hV,hV']
  module

lemma chiral_sum (z : Phase) :
    symbol z + gammaFive * symbol z * gammaFive = (2 * scalar z) • (1 : Dispersion.Spin) := by
  rw [Dispersion.split,Matrix.mul_add,slash_five,Matrix.add_mul,mul_smul_comm,
    Matrix.mul_one,smul_mul_assoc,five_sq,neg_mul,Matrix.mul_assoc,five_sq,Matrix.mul_one]
  module

lemma star_action (h : Joint cut z u) :
    (2:ℝ) • (star (flat cut) *ᵥ u) = onSpin (gammaFive * symbol z * gammaFive) *ᵥ u := by
  have hj : Joint cut z (onSpin gammaFive *ᵥ u) := by
    intro i
    rw [Matrix.mulVec_mulVec,← spin_hop,← Matrix.mulVec_mulVec,h i,Matrix.mulVec_smul]
  rw [star_flat,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_smul,
    flat,hj.action,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,spin_mul,spin_mul,Matrix.mul_assoc]

lemma sym_action (h : Joint cut z u) :
    (flat cut + star (flat cut)) *ᵥ u = scalar z • u := by
  apply (smul_right_injective _ (two_ne_zero (α:=ℝ)))
  dsimp only
  rw [Matrix.add_mulVec,smul_add,star_action h,flat,h.action,← Matrix.add_mulVec,
    ← Dispersion.spin_add,chiral_sum,Dispersion.spin_scale,spin_one,Matrix.smul_mulVec,
    Matrix.one_mulVec,smul_smul]

theorem gram_action (h : Joint cut (frequency k) u) :
    (star (flat cut) * flat cut) *ᵥ u = eigen k • u := by
  rw [real_part,Matrix.smul_mulVec,sym_action h,smul_smul,eigen,one_div,← div_eq_inv_mul]

end ChargeLimit.Propagator
