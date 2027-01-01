import TargetMassCoefficients.Positive

/-! The complex mass pencil of the original overlap. No spectral basis is chosen. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}

theorem on_axis (V : FieldOp N) (hV : star V * V = 1) (z : ℂ)
    (v : Component N → ℂ) (hv : v ≠ 0)
    (h : (1 + z) • v = -((1 - z) • (V *ᵥ v))) : z.re = 0 := by
  have iso : star (V *ᵥ v) ⬝ᵥ (V *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.star_eq_conjTranspose, hV, Matrix.vecMul_one]
  have f := congrArg (fun x : Component N → ℂ => star x ⬝ᵥ x) h
  simp only [star_neg, star_smul, neg_dotProduct, dotProduct_neg, neg_neg, smul_dotProduct,
    dotProduct_smul, iso, ← mul_assoc, mul_neg, smul_eq_mul] at f
  have hn : star v ⬝ᵥ v ≠ 0 := fun e => hv (dotProduct_star_self_eq_zero.mp e)
  have g := congrArg Complex.re (mul_right_cancel₀ hn f)
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.one_re,
    Complex.one_im] at g
  linarith

theorem det_axis (cut : Paper.Lattice N) (U : GaugeField N) (h : Regular U) (z : ℂ)
    (H : (centeredD (overlap cut U) z).det = 0) : z.re = 0 := by
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr H
  obtain ⟨V, unitV, -, e⟩ := overlap_form cut U h
  have g : (2 : ℂ) • centeredD (overlap cut U) z =
      (1 + z) • (1 : FieldOp N) + (1 - z) • V := by
    rw [centeredD, e]
    module
  have he := congrArg (fun A : FieldOp N => A *ᵥ v) g
  simp only [Matrix.smul_mulVec, hz, smul_zero, Matrix.add_mulVec, Matrix.one_mulVec] at he
  exact on_axis V unitV z v hv (eq_neg_of_add_eq_zero_left he.symm)

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.on_axis
#print axioms TargetMassCoefficients.det_axis
