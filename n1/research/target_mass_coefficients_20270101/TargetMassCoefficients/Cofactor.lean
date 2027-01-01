import TargetMassCoefficients.Directions

/-! Trace identity in dimension twelve per site. The only division in a density is by the common nonzero vacuum. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}

theorem square_actual (cut : Paper.Lattice N) (U : GaugeField N) (h : Regular U)
    (f : Grassmann N →ₗ[ℂ] ℂ) (hf : ∀ i x, f (Paper.deriv i x) = 0) :
    let A := onSpin chargeConj * overlap cut U
    let H := onSpin chargeConj * (1 - overlap cut U)
    let G := gaussianOn A
    let X := slots f G
    let p := f G
    let q := f (G * form H)
    let r := f (G * (form H) ^ 2) / 2
    trace (Xᴴ * X) = Fintype.card (Component N) * star p * p +
      2 * star q * q + 4 * star p * r := by
  intro A H G X p q r
  obtain ⟨hu, hc⟩ := actual_grams cut U h
  obtain ⟨ha, hh⟩ := skew_directions cut U h
  refine pair_square hu hc (first_equation hf A ha) (second_equation hf A H ha hh)
    (charge_trace H hh f G) ?_
  dsimp only [r]
  rw [charge_trace H hh f (G * form H), mul_assoc G, sq]
  ring

theorem frobenius (X : FieldOp N) :
    trace (Xᴴ * X) = ↑(∑ i, ∑ j, ‖X i j‖ ^ 2 : ℝ) := by
  rw [trace, Complex.ofReal_sum]
  simp only [diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.sq_norm, Complex.star_def, Complex.mul_conj]

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.square_actual
#print axioms TargetMassCoefficients.frobenius
