import JetDefs

/-! Spin and colour contractions of the two trial waves. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

theorem jet_wave_right (N : Side) (l : Label) (M Q P : Op SpinIdx) :
    jetWave N l M Q * P = jetWave N l (M * P) (Q * P) := by
  ext ⟨x,i,c⟩ j
  rw [Matrix.mul_apply]
  by_cases hc : c = (0,0)
  · simp only [jetWave,Matrix.of_apply,if_pos hc,← Matrix.smul_mul,← add_mul,
      Matrix.mul_apply,Finset.mul_sum,mul_assoc]
  simp [jetWave,hc]

theorem jetZ_right (N : Side) (l : Label) (exc : exceptional l = true) :
    jetZ N l = jetY N l * (-(cutG N (blockL l) * gammaOp (axisA l) * gammaOp (axisB l))) := by
  obtain ⟨_,ha,hb,hab,_⟩ := cut_spec l exc
  rw [jetY,jetZ,jet_wave_right]
  congr 1
  · rw [mul_neg,← mul_assoc,← mul_assoc,cutG_swap N _ _ ha,neg_mul,neg_mul,neg_neg,
      mul_assoc (cutG _ _),gammaOne,mul_one]
  rw [mul_neg,← mul_assoc,← mul_assoc,cutG_swap N _ _ hb,neg_mul,neg_mul,neg_neg,
    mul_assoc (cutG _ _),gammaSwap _ _ hab.symm,mul_neg,neg_mul,
    mul_assoc (cutG _ _),mul_assoc,gammaOne,mul_one]

theorem jet_spin_gram (a b : Axis) (hab : a ≠ b) (u : ℝ) :
    let T := Real.cos u • gammaOp a + Real.sin u • gammaOp b
    Tᴴ * T = 1 := by
  dsimp only
  rw [← Matrix.star_eq_conjTranspose,star_add,star_smul,star_smul,star_trivial (Real.cos u),star_trivial (Real.sin u),
    (gammaAdj a).star_eq,(gammaAdj b).star_eq,add_mul,mul_add,mul_add]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,gammaOne,gammaSwap b a hab.symm,
    smul_neg,mul_comm (Real.sin u) (Real.cos u)]
  rw [← add_assoc, add_neg_cancel_right,← add_smul,← sq,← sq,Real.cos_sq_add_sin_sq,one_smul]

theorem jetY_gram (N : Side) (l : Label) (exc : exceptional l = true) :
    (jetY N l)ᴴ * jetY N l = 1 := by
  let T (x : Site N) := Real.cos (cutPhase (sideL l) x) • gammaOp (axisA l) +
    Real.sin (cutPhase (sideL l) x) • gammaOp (axisB l)
  have hT (x : Site N) : (T x)ᴴ * T x = 1 :=
    jet_spin_gram _ _ (cut_spec l exc).2.2.2.1 _
  have hn : (Fintype.card (Site N) : ℂ) * (star (normF N)⁻¹ * (normF N)⁻¹) = 1 := by
    have hi : (N.val : ℂ) ≠ 0 := by exact_mod_cast N.property.ne'
    simp only [site_card,Nat.cast_pow,normF,star_inv₀,star_pow,star_natCast]
    field_simp
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have he (x : Site N) :
      ∑ r, (jetY N l)ᴴ i (x,r) * jetY N l (x,r) j =
        (star (normF N)⁻¹ * (normF N)⁻¹) * (1 : Op SpinIdx) i j := by
    rw [← hT x,Matrix.mul_apply,Finset.mul_sum,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single (0,0)]
    · simp only [Matrix.conjTranspose_apply,jetY,jetWave,Matrix.of_apply,if_true,star_mul,T]
      ring
    · intro c _ hc
      simp [jetY,jetWave,hc]
    simp
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, hn, one_mul]

theorem cross_gram (N : Side) (l : Label) (exc : exceptional l = true) :
    (jetY N l)ᴴ * jetZ N l = -(cutG N (blockL l) * gammaOp (axisA l) * gammaOp (axisB l)) := by
  rw [jetZ_right N l exc,← Matrix.mul_assoc,jetY_gram N l exc,Matrix.one_mul]

theorem perpendicular (N : Side) (l : Label) (exc : exceptional l = true) :
    (cutBasis N l)ᴴ * jetZ N l = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  rintro ⟨x,k,c⟩ _
  rw [Matrix.conjTranspose_apply,basis_entry N l exc]
  by_cases hc : c = (0,2)
  · subst c
    simp [jetZ,jetWave]
  simp [hc]

#print axioms jet_wave_right
#print axioms jetZ_right
#print axioms jet_spin_gram
#print axioms jetY_gram
#print axioms cross_gram
#print axioms perpendicular
end Actual1655.EvenFlux
