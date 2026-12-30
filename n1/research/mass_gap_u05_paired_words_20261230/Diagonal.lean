import PairedWords.Semidefinite

/-! A bound on only the diagonal of an auxiliary Gram matrix controls every entry, including its phase. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate ComplexOrder
variable {I : Type} [Fintype I]

variable {M : I → I → ℂ}

theorem Gram.cost (h : Gram M) (i j : I) (z : ℂ) :
    0 ≤ (M i i + z * M i j + conj z * M j i + conj z * z * M j j).re := by
  classical
  let e (k : I) (l : I) := if l = k then (1:ℂ) else 0
  have a (k l : I) : cross (e k) (e l) M = M k l := by
    simp [cross,e,ite_mul,mul_ite]
  have d (k : I) : quadratic (e k) M = M k k := a k k
  obtain ⟨t,ht,hq⟩ := h (fun k => e i k + z * e j k)
  rw [polarization,d,d,a,a] at hq
  rwa [hq,Complex.ofReal_re]

theorem Gram.from_diagonal (h : Gram M) (i j : I) :
    ‖M i j‖ ≤ (M i i).re + (M j j).re := by
  have hr := h.cost i j 1
  have hr' := h.cost i j (-1)
  have hi := h.cost i j Complex.I
  have hi' := h.cost i j (-Complex.I)
  have he : M j i = conj (M i j) := (gram_hermitian h j i).symm
  rw [he] at hr hr' hi hi'
  simp only [map_one,map_neg,one_mul,neg_mul,mul_neg,Complex.conj_I,Complex.I_mul_I,neg_neg,
    Complex.add_re,Complex.neg_re,Complex.I_mul_re,Complex.conj_re,Complex.conj_im] at hr hr' hi hi'
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rcases le_total 0 (M i j).re with h1|h1 <;> rcases le_total 0 (M i j).im with h2|h2
    <;> simp [abs_of_nonneg,abs_of_nonpos,h1,h2] <;> linarith

#print axioms PairedWords.Gram.cost
#print axioms PairedWords.Gram.from_diagonal

end PairedWords
end
