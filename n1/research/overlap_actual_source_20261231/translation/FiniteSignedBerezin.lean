import FiniteTargetTranslation

/-! Determinant-one spin-lift and literal Paper.Target Berezin normalization.
The proof is at actual 4-spin × 3-colour slot multiplicity, for a unit physical
translation on an arbitrary finite torus. -/
set_option autoImplicit false
noncomputable section
open Paper Matrix
open scoped BigOperators
namespace Step17Prep.Finite
variable {N : ℕ+}

/-- The permutation replicated on twelve independent spin-colour slots. -/
theorem componentTranslation_sign (d : Paper.Lattice N) :
    Equiv.Perm.sign (componentTranslation d) = 1 := by
  classical
  have he : componentTranslation d = Equiv.prodCongrLeft (fun _ : Fin 4 × Fin 3 => siteTranslation d) := by
    ext p <;> rfl
  rw [he, Equiv.Perm.sign_prodCongrLeft]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [show 4*3 = 2*6 by decide, pow_mul, Int.units_sq, one_pow]

/-- Row p is the signed relocated generator at the actual destination slot. -/
def signedRows (cut : Paper.Lattice N) (μ : Fin 4) : FieldOp N :=
  (Matrix.diagonal (fun p : Component N => seam cut p.1 μ)).submatrix id
    (componentTranslation (unitStep μ)).symm

@[simp] theorem signedRows_apply (cut : Paper.Lattice N) (μ : Fin 4) (p q : Component N) :
    signedRows cut μ p q = if componentTranslation (unitStep μ) p = q then seam cut p.1 μ else 0 := by
  classical
  unfold signedRows
  rw [Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply]
  simp [Equiv.eq_symm_apply]

/-- The two signs are even independently: the site permutation has twelve
copies, and each crossed-site sign also appears twelve times. -/
theorem signedRows_det (cut : Paper.Lattice N) (μ : Fin 4) :
    (signedRows cut μ).det = 1 := by
  classical
  unfold signedRows
  rw [Matrix.det_permute']
  change (↑↑(Equiv.Perm.sign ((componentTranslation (unitStep μ))⁻¹)) : ℂ) * _ = 1
  rw [Equiv.Perm.sign_inv, componentTranslation_sign, Matrix.det_diagonal]
  simp only [Units.val_one, Int.cast_one, one_mul]
  rw [Fintype.prod_prod_type]
  apply Finset.prod_eq_one
  intro x hx
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  unfold seam
  split <;> norm_num

/-- Source generator substitution, acting on the actual Target Grassmann algebra. -/
def signedSubst (cut : Paper.Lattice N) (μ : Fin 4) : Grassmann N →ₐ[ℂ] Grassmann N :=
  ExteriorAlgebra.map (Matrix.toLin' (signedRows cut μ)ᵀ)

@[simp] theorem signedSubst_gluino (cut : Paper.Lattice N) (μ : Fin 4) (p : Component N) :
    signedSubst cut μ (gluino p) = seam cut p.1 μ • gluino (componentTranslation (unitStep μ) p) := by
  unfold signedSubst gluino
  rw [ExteriorAlgebra.map_apply_ι, ← map_smul]
  congr 1
  ext q
  rw [Matrix.toLin'_apply, Matrix.mulVec_single]
  simp only [MulOpposite.op_one, one_smul, Matrix.col_apply, Matrix.transpose_apply, signedRows_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases h : componentTranslation (unitStep μ) p = q
  · simp [h]
  · simp [h, Ne.symm h]

/-- The determinant-one change of variables preserves the exact Target Berezin
coefficient, with no choice of a different generator ordering or Pfaffian sign. -/
theorem signed_berezin (cut : Paper.Lattice N) (μ : Fin 4) (X : Grassmann N) :
    berezin (signedSubst cut μ X) = berezin X := by
  have he : berezin ∘ₗ (signedSubst cut μ).toLinearMap = (berezin : Grassmann N →ₗ[ℂ] ℂ) := by
    apply ExteriorAlgebra.lhom_ext
    intro k
    ext v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    unfold signedSubst berezin
    rw [ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.liftAlternating_apply_ιMulti,
      ExteriorAlgebra.liftAlternating_apply_ιMulti]
    split_ifs with hk
    · change (Pi.basisFun ℂ (Component N)).det (⇑(Matrix.toLin' (signedRows cut μ)ᵀ) ∘ fun p => v _) = _
      rw [Module.Basis.det_comp, LinearMap.det_toLin', Matrix.det_transpose, signedRows_det, one_mul]
      rfl
    · simp
  exact LinearMap.congr_fun he X

/-- Even bilinear, including the constant -6, transforms without a seam sign. -/
theorem signedSubst_bilinear (cut : Paper.Lattice N) (μ : Fin 4) (x : Paper.Lattice N)
    (U : GaugeField (N*2)) (upper : Bool) :
    signedSubst cut μ (latticeField x (translateGauge (fineDisplacement (unitStep μ)) U) (.bilinear upper)) =
      latticeField (x+unitStep μ) U (.bilinear upper) := by
  unfold latticeField
  simp only [map_sub, map_sum, map_smul, map_mul, signedSubst_gluino]
  congr 1
  swap
  · rw [map_nsmul, map_one]
  apply Finset.sum_congr rfl
  intro α hα
  apply Finset.sum_congr rfl
  intro β hβ
  apply Finset.sum_congr rfl
  intro a ha
  rw [smul_mul_smul_comm, ← mul_smul, seam_sq, mul_one]
  rfl

/-- Odd field-strength x gluino has exactly one AP sign, with the same
original forward plaquette and physical orientation. -/
theorem signedSubst_strength (cut : Paper.Lattice N) (μ : Fin 4) (x : Paper.Lattice N)
    (U : GaugeField (N*2)) (ρ σ α : Fin 4) :
    signedSubst cut μ (latticeField x (translateGauge (fineDisplacement (unitStep μ)) U) (.strength ρ σ α)) =
      seam cut x μ • latticeField (x+unitStep μ) U (.strength ρ σ α) := by
  unfold latticeField
  simp only [map_sum, map_smul, signedSubst_gluino, fieldStrength_translate, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [smul_comm]
  rfl

#print axioms componentTranslation_sign
#print axioms signedRows_det
#print axioms signedSubst_gluino
#print axioms signed_berezin
#print axioms signedSubst_bilinear
#print axioms signedSubst_strength
end Step17Prep.Finite
