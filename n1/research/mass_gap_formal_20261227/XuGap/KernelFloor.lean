import XuGap.KernelPairing

/-!
# The least eigenvalue and the shifted quaternionic compression
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

open Matrix
open scoped ComplexOrder Matrix

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}

variable (P : KernelPairing ι)

theorem KernelPairing.real_sub (x y : ι → ℂ) (r : ℝ) :
    P.J (x - (r:ℂ) • y) = P.J x - (r:ℂ) • P.J y := by
  apply sub_eq_zero.mp
  apply _root_.dotProduct_eq_zero_iff.mp
  intro w
  have t : ∃ z, w = star (P.J z) := ⟨P.J (-star w),by rw [P.square,neg_neg,star_star]⟩
  obtain ⟨z,rfl⟩ := t
  rw [dotProduct_comm,dotProduct_sub,dotProduct_sub,dotProduct_smul,P.flip,P.flip,P.flip,
    star_sub,star_smul,sub_dotProduct,smul_dotProduct,Complex.star_def,Complex.conj_ofReal,
    sub_self]

variable [DecidableEq ι]

theorem KernelPairing.shift (c : ∀ x, A *ᵥ P.J x = P.J (A *ᵥ x)) (r : ℝ) (x : ι → ℂ) :
    (A - (r:ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ P.J x =
        P.J ((A - (r:ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ x) := by
  simp only [sub_mulVec,smul_mulVec_assoc,one_mulVec,P.real_sub,c]

theorem kernel_spectral_floor (h : A.IsHermitian) {r : ℝ}
    (e : ∀ i, r ≤ h.eigenvalues i) :
    (A - (r:ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  let U : Matrix ι ι ℂ := h.eigenvectorUnitary
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (h.eigenvalues i : ℂ))
  have s : A = U * D * Uᴴ := h.spectral_theorem
  have u : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  have k : (D - (r:ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
    unfold D
    rw [← diagonal_one,← Matrix.diagonal_smul,Matrix.diagonal_sub,
      posSemidef_diagonal_iff]
    intro i
    simp only [Pi.smul_apply,smul_eq_mul,mul_one,sub_nonneg,Complex.real_le_real]
    exact e i
  have d := k.mul_mul_conjTranspose_same U
  rwa [mul_sub,sub_mul,Matrix.mul_smul,mul_one,Matrix.smul_mul,u,← s] at d

theorem kernel_least_positive [Nonempty ι] (h : A.PosDef) :
    ∃ i, 0 < h.1.eigenvalues i ∧
      (A - (h.1.eigenvalues i:ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  obtain ⟨i,_,t⟩ := Finset.exists_min_image Finset.univ h.1.eigenvalues Finset.univ_nonempty
  exact ⟨i,h.eigenvalues_pos i,kernel_spectral_floor h.1 (fun j => t j (Finset.mem_univ j))⟩


#print axioms XuGap.KernelPairing.real_sub
#print axioms XuGap.KernelPairing.shift
#print axioms XuGap.kernel_spectral_floor
#print axioms XuGap.kernel_least_positive

end XuGap
