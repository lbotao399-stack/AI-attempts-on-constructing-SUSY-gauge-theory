import PencilGap

/-! Move a gapped Hermitian matrix into the band of the source sign
series by a single Newton step. Only the endpoint signs are compared.
The interior Wilson interpolation need not itself satisfy Safe. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.CF
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

theorem pencil_scalar (x : ℝ) (lo : 7/60 ≤ x^2) (hi : x^2 ≤ 256) :
    x*x⁻¹ = 1 ∧
    1 ≤ (1/2*(x+x⁻¹))^2 ∧ (1/2*(x+x⁻¹))^2 ≤ 256 ∧
    (0 < 1/2*(x+x⁻¹) ↔ 0 < x) := by
  have nz : x ≠ 0 := by intro z; rw [z] at lo; norm_num at lo
  have inv := mul_inv_cancel₀ nz
  have l := mul_le_mul_of_nonneg_right lo (sq_nonneg x⁻¹)
  rw [← mul_pow,inv] at l
  refine ⟨inv,?_,?_,?_⟩
  · nlinarith only [inv,sq_nonneg (x-x⁻¹)]
  · nlinarith only [hi,l,sq_nonneg (x-x⁻¹)]
  constructor
  · contrapose!
    intro hn
    linarith [inv_nonpos.mpr hn]
  intro p
  exact mul_pos (by norm_num) (add_pos p (inv_pos.mpr p))

variable {I : Type} [Fintype I] [DecidableEq I]

def pencilNewton (A : Op I) : Op I := (1/2:ℝ) • (A + A⁻¹)

theorem pencil_norm_square (H : Op I) (hs : IsSelfAdjoint H) :
    ‖H‖ ≤ 16 ↔ H^2 ≤ (256:ℝ) • (1:Op I) := by
  constructor
  · intro h
    have q : ‖H^2‖ ≤ 256 := by
      rw [sq]
      exact (norm_mul_le _ _).trans ((mul_self_le_mul_self (norm_nonneg H) h).trans
        (by norm_num))
    exact (op_le_norm_one (hs.pow 2)).trans (smul_le_smul_of_nonneg_right q zero_le_one)
  intro h
  have q : ‖H^2‖ ≤ 256 := by
    apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (by norm_num) hs.sq_nonneg).mpr
    rw [Algebra.algebraMap_eq_smul_one]
    exact h
  have e : ‖H^2‖ = ‖H‖*‖H‖ := by
    have hstar := CStarRing.norm_star_mul_self (x:=H)
    rw [hs.star_eq] at hstar
    rw [sq,hstar]
  nlinarith only [q,e]

variable [Nonempty I]

theorem pencil_newton (A : Op I) (sa : IsSelfAdjoint A) (bound : ‖A‖ ≤ 16)
    (gap : (7/60:ℝ) • (1:Op I) ≤ A*A) :
    A.det ≠ 0 ∧ Safe (pencilNewton A) ∧
      (Safe A → polarity (pencilNewton A) = polarity A) := by
  have upper := (pencil_norm_square A sa).mp bound
  obtain ⟨U,d,rfl⟩ := spectral_exists A sa
  rw [← sq,← spectral_one U,spectral_smul,spectral_pow,spectral_le] at gap
  rw [← spectral_one U,spectral_smul,spectral_pow,spectral_le] at upper
  have lo (i : I) : 7/60 ≤ (d i)^2 := by simpa using gap i
  have hi (i : I) : (d i)^2 ≤ 256 := by simpa using upper i
  have scal (i : I) := pencil_scalar (d i) (lo i) (hi i)
  have inv : spectral U d * spectral U d⁻¹ = 1 := by
    rw [spectral_mul,← spectral_one U]
    apply congrArg (spectral U)
    funext i
    exact (scal i).1
  let f : I → ℝ := (1/2:ℝ) • (d + d⁻¹)
  have eq : pencilNewton (spectral U d) = spectral U f := by
    rw [pencilNewton,Matrix.inv_eq_right_inv inv,spectral_add,spectral_smul]
  rw [eq]
  have safe : Safe (spectral U f) := by
    refine ⟨spectral_adjoint ..,?_,?_⟩
    · rw [pencil_norm_square _ (spectral_adjoint ..),← spectral_one U,spectral_smul,
        spectral_pow,spectral_le]
      intro i
      simpa using (show (f i)^2 ≤ 256 from (scal i).2.2.1)
    rw [← spectral_one U,spectral_smul,spectral_pow,spectral_le]
    intro i
    simpa using (show 1/2 ≤ (f i)^2 from (le_trans (by norm_num : (1:ℝ)/2 ≤ 1)
      (scal i).2.1))
  refine ⟨Matrix.det_ne_zero_of_right_inverse inv,safe,?_⟩
  intro orig
  rw [polarity_spectral U f safe,polarity_spectral U d orig]
  apply congrArg (spectral U)
  funext i
  have h : 0 < f i ↔ 0 < d i := (scal i).2.2.2
  simp only [signRoles,h]

#print axioms pencil_scalar
#print axioms pencil_norm_square
#print axioms pencil_newton
end Actual1655.EvenFlux
