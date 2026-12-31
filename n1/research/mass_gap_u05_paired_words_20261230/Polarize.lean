import PairedWords.Form

/-! Real diagonal values determine all the conjugation identities. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate ComplexOrder
variable {I : Type} [Fintype I]

def cross (c d : I → ℂ) (M : I → I → ℂ) : ℂ :=
  ∑ i, ∑ j, star (c i) * d j * M i j

def Gram (M : I → I → ℂ) : Prop :=
  ∀ c, ∃ t : ℝ, 0 ≤ t ∧ quadratic c M = (t : ℂ)

theorem polarization (M : I → I → ℂ) (c d : I → ℂ) (z : ℂ) :
    quadratic (fun i => c i + z * d i) M =
    quadratic c M + z * cross c d M + conj z * cross d c M +
      conj z * z * quadratic d M := by
  simp only [quadratic,cross,Finset.mul_sum,← Finset.sum_add_distrib,Complex.star_def,
    map_add,map_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem cross_symm {M : I → I → ℂ} (h : Gram M) (c d : I → ℂ) :
    star (cross d c M) = cross c d M := by
  have r (x : I → ℂ) : (quadratic x M).im = 0 := by
    obtain ⟨t,_,e⟩ := h x
    rw [e,Complex.ofReal_im]
  have p := r (fun i => c i + (1 : ℂ) * d i)
  have q := r (fun i => c i + Complex.I * d i)
  rw [polarization] at p q
  simp only [map_one,one_mul,Complex.conj_I,neg_mul,Complex.I_mul_I,neg_neg,
    Complex.add_im,Complex.neg_im,Complex.I_mul_im,r,zero_add,add_zero] at p q
  apply Complex.ext
  · rw [Complex.star_def,Complex.conj_re]
    linarith
  · rw [Complex.star_def,Complex.conj_im]
    linarith

theorem gram_hermitian {M : I → I → ℂ} (h : Gram M) (i j : I) : star (M j i) = M i j := by
  classical
  let e (k : I) (l : I) := if l = k then (1:ℂ) else 0
  have a (k l : I) : cross (e k) (e l) M = M k l := by
    simp [cross,e,ite_mul,mul_ite]
  rw [← a,← a i j]
  exact cross_symm h _ _

#print axioms PairedWords.cross
#print axioms PairedWords.Gram
#print axioms PairedWords.polarization
#print axioms PairedWords.cross_symm
#print axioms PairedWords.gram_hermitian

end PairedWords
end
