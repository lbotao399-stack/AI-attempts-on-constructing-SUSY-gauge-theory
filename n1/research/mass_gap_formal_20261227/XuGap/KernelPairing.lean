import XuGap.KernelTrace

/-!
# Half-trace bound from quaternionic symmetry without diagonalization
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

open Matrix
open scoped ComplexOrder Matrix

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}

/-- The charge-conjugation isometry on the complex zero modes. -/
structure KernelPairing (ι : Type*) [Fintype ι] where
  J : (ι → ℂ) → (ι → ℂ)
  flip : ∀ x y, star (J x) ⬝ᵥ J y = star y ⬝ᵥ x
  square : ∀ x, J (J x) = -x

variable (P : KernelPairing ι)

theorem KernelPairing.orthogonal (x : ι → ℂ) : star x ⬝ᵥ P.J x = 0 := by
  have e := P.flip (P.J x) x
  rw [P.square,star_neg,neg_dotProduct] at e
  have t : (2:ℂ) * (star x ⬝ᵥ P.J x) = 0 := by
    rw [two_mul,← neg_eq_iff_add_eq_zero]
    exact e
  exact (mul_eq_zero.mp t).resolve_left (by norm_num)

theorem KernelPairing.expectation (h : A.PosSemidef)
    (c : ∀ x, A *ᵥ P.J x = P.J (A *ᵥ x)) (x : ι → ℂ) :
    star (P.J x) ⬝ᵥ A *ᵥ P.J x = star x ⬝ᵥ A *ᵥ x := by
  rw [c,P.flip,star_mulVec,h.1.eq,← dotProduct_mulVec]

theorem kernel_cancel {z w : ℂ} (h : 0 < z) (e : 0 ≤ z*w) : 0 ≤ w := by
  obtain ⟨p,q⟩ := Complex.pos_iff.mp h
  rw [Complex.nonneg_iff,Complex.mul_re,Complex.mul_im,← q,zero_mul,zero_mul,
    sub_zero,add_zero] at e
  exact Complex.nonneg_iff.mpr ⟨nonneg_of_mul_nonneg_right e.1 p,
    ((mul_eq_zero.mp e.2.symm).resolve_left p.ne').symm⟩

variable [DecidableEq ι]

theorem paired_trace (h : A.PosSemidef) {x y : ι → ℂ}
    (p : star x ⬝ᵥ y = 0) (s : star y ⬝ᵥ y = star x ⬝ᵥ x)
    (e : star y ⬝ᵥ A *ᵥ y = star x ⬝ᵥ A *ᵥ x) :
    0 ≤ A.trace / 2 * (star x ⬝ᵥ x) - star x ⬝ᵥ A *ᵥ x := by
  by_cases hx : x = 0
  · simp [hx]
  have t := kernel_trace_nonneg (h.mul_mul_conjTranspose_same (otherLines x y))
  rw [otherLines_dagger,trace_mul_cycle,otherLines_square p s,Matrix.smul_mul,
    trace_smul,smul_eq_mul,trace_mul_comm] at t
  unfold otherLines at t
  rw [mul_sub,Matrix.mul_smul,mul_one,mul_add,trace_sub,trace_smul,smul_eq_mul,
    trace_add,kernelLine_read,kernelLine_read,e] at t
  refine kernel_cancel (mul_pos (dotProduct_star_self_pos_iff.mpr hx) (show (0:ℂ) < 2 by norm_num)) ?_
  convert t using 1
  ring

/-- The complement on a quaternionic two-plane is positive.
The proof of positivity works in arbitrary finite paired rank. -/
theorem KernelPairing.complement (h : A.PosSemidef)
    (c : ∀ x, A *ᵥ P.J x = P.J (A *ᵥ x)) :
    ((A.trace / 2) • (1 : Matrix ι ι ℂ) - A).PosSemidef := by
  constructor
  · apply IsHermitian.sub _ h.1
    unfold IsHermitian
    rw [conjTranspose_smul,conjTranspose_one,star_div₀,← trace_conjTranspose,h.1.eq]
    simp
  intro x
  rw [sub_mulVec,smul_mulVec_assoc,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  exact paired_trace h (P.orthogonal x) (P.flip x x) (P.expectation h c x)


#print axioms XuGap.KernelPairing.orthogonal
#print axioms XuGap.KernelPairing.expectation
#print axioms XuGap.kernel_cancel
#print axioms XuGap.paired_trace
#print axioms XuGap.KernelPairing.complement

end XuGap
