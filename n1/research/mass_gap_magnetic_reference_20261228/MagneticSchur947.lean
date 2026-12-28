import Mathlib
namespace XuGap.MagneticSchur947

section Algebra
variable {U V W Z : Type*}
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z]

/-- Exact graph-domain Schur elimination on the two complement modules.
D is the actual complement isomorphism; no positivity or square-block
assumption is used. -/
theorem schur_kernel_iff
    (A : U →ₗ[ℂ] W) (B : V →ₗ[ℂ] W)
    (C : U →ₗ[ℂ] Z) (D : V ≃ₗ[ℂ] Z)
    (x : U) (y : V) :
    (A x+B y=0 ∧ C x+D y=0) ↔
      (y = -D.symm (C x) ∧ A x-B (D.symm (C x))=0) := by
  constructor
  · rintro ⟨h1,h2⟩
    have hy : y = -D.symm (C x) := by
      apply D.injective
      simp only [map_neg,LinearEquiv.apply_symm_apply]
      calc
        D y = (C x+D y)-C x := by abel
        _ = -(C x) := by rw [h2]; simp
    refine ⟨hy,?_⟩
    rw [hy,map_neg,←sub_eq_add_neg] at h1
    exact h1
  · rintro ⟨hy,h1⟩
    constructor
    · rw [hy,map_neg,←sub_eq_add_neg]
      exact h1
    · simp [hy]

/-- Exact triangular coordinate operation diagonalizes the block map,
with appropriate distinct domain and codomain complement spaces. -/
theorem schur_block_elimination
    (A : U →ₗ[ℂ] W) (B : V →ₗ[ℂ] W)
    (C : U →ₗ[ℂ] Z) (D : V ≃ₗ[ℂ] Z)
    (x : U) (y : V) :
    let z := y-D.symm (C x)
    let w := A x+B z
    let h := C x+D z
    (w-B (D.symm h),h) = (A x-B (D.symm (C x)),D y) := by
  dsimp
  simp only [map_sub, LinearEquiv.apply_symm_apply]
  have he : C x+(D y-C x)=D y := by abel
  rw [he, LinearEquiv.symm_apply_apply]
  congr 1
  abel

end Algebra

section Norm
variable {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- If the leading finite zero-mode block has a strictly positive floor
and the O(ε²) Schur correction is smaller, the perturbed finite block
remains injective. The analytic estimate on the actual correction is
an input, not inferred from this lemma. -/
theorem small_schur_perturbation_injective
    (A R : U →ₗ[ℂ] W) (ε m k : ℝ) (hε : 0 < ε)
    (hsmall : ε*k < m)
    (hA : ∀ x, m*‖x‖ ≤ ‖A x‖)
    (hR : ∀ x, ‖R x‖ ≤ k*‖x‖) :
    Function.Injective ((ε:ℂ) • A - ((ε:ℂ)^2) • R) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  by_contra hn
  have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hn
  have heq : (ε:ℂ) • A x = ((ε:ℂ)^2) • R x := by
    apply sub_eq_zero.mp
    exact hx
  have he := congrArg norm heq
  simp only [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hε] at he
  have hl := mul_le_mul_of_nonneg_left (hA x) hε.le
  have hh := mul_le_mul_of_nonneg_left (hR x) (sq_nonneg ε)
  have hz : ε*m*‖x‖ ≤ ε^2*k*‖x‖ := by nlinarith only [he,hl,hh]
  have hpos : 0 < ε*(m-ε*k)*‖x‖ :=
    mul_pos (mul_pos hε (sub_pos.mpr hsmall)) hnpos
  nlinarith only [hz,hpos]

end Norm
end XuGap.MagneticSchur947

#print axioms XuGap.MagneticSchur947.schur_kernel_iff
#print axioms XuGap.MagneticSchur947.schur_block_elimination
#print axioms XuGap.MagneticSchur947.small_schur_perturbation_injective
