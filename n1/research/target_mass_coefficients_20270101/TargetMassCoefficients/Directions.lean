import TargetMassCoefficients.Square

/-! The two actual overlap directions have vanishing cross Gram sum and total Gram matrix one. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}

theorem charge_isometry :
    (onSpin (N := N) chargeConj)ᴴ * onSpin chargeConj = 1 := by
  change ((onSpin (N := N) chargeConj).map star)ᵀ * onSpin chargeConj = 1
  rw [spin_conj, charge_conj, charge_transpose, neg_mul, field_square, neg_neg]

theorem corners {A H : FieldOp N} (hp : (A + H)ᴴ * (A + H) = 1)
    (hm : (A - H)ᴴ * (A - H) = 1) :
    Aᴴ * A + Hᴴ * H = 1 ∧ Hᴴ * A + Aᴴ * H = 0 := by
  rw [Matrix.conjTranspose_add, add_mul, mul_add, mul_add] at hp
  rw [Matrix.conjTranspose_sub, sub_mul, mul_sub, mul_sub] at hm
  constructor
  · ext i j
    have p := congrFun (congrFun hp i) j
    have m := congrFun (congrFun hm i) j
    simp only [Matrix.add_apply, Matrix.sub_apply] at p m ⊢
    linear_combination p / 2 + m / 2
  · ext i j
    have p := congrFun (congrFun hp i) j
    have m := congrFun (congrFun hm i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at p m ⊢
    linear_combination p / 2 - m / 2

theorem actual_grams (cut : Paper.Lattice N) (U : GaugeField N) (h : Regular U) :
    let A := onSpin chargeConj * overlap cut U
    let H := onSpin chargeConj * (1 - overlap cut U)
    Aᴴ * A + Hᴴ * H = 1 ∧ Hᴴ * A + Aᴴ * H = 0 := by
  obtain ⟨V, hv, -, hvd⟩ := overlap_form cut U h
  have e : overlap cut U - (1 - overlap cut U) = V := by rw [hvd]; module
  apply corners
  · rw [← mul_add, add_sub_cancel, mul_one, charge_isometry]
  · rw [← mul_sub, e, Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc _ (onSpin _),
      charge_isometry, one_mul]
    exact hv

theorem skew_directions (cut : Paper.Lattice N) (U : GaugeField N) (h : Regular U) :
    let A := onSpin chargeConj * overlap cut U
    let H := onSpin chargeConj * (1 - overlap cut U)
    Aᵀ = -A ∧ Hᵀ = -H := by
  dsimp only
  have a : (onSpin chargeConj * overlap cut U)ᵀ = -(onSpin chargeConj * overlap cut U) := by
    rw [Matrix.transpose_mul, charge_transpose, mul_neg, overlap_transpose cut U h]
  refine ⟨a, ?_⟩
  rw [mul_sub, mul_one, Matrix.transpose_sub, charge_transpose, a, neg_sub_neg, neg_sub]

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.charge_isometry
#print axioms TargetMassCoefficients.corners
#print axioms TargetMassCoefficients.actual_grams
#print axioms TargetMassCoefficients.skew_directions
