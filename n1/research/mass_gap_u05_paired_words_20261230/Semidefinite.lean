import PairedWords.Polarize

/-! The complex matrix predicate, including Hermiticity and positive rescaling. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate ComplexOrder
variable {I : Type} [Fintype I]

theorem quadratic_dot (M : Matrix I I ℂ) (c : I → ℂ) :
    quadratic c M = star c ⬝ᵥ M *ᵥ c := by
  simp only [quadratic,Matrix.mulVec,dotProduct,Pi.star_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem gram_iff (M : Matrix I I ℂ) : Gram M ↔ M.PosSemidef := by
  constructor
  · intro h
    refine ⟨Matrix.IsHermitian.ext (gram_hermitian h),?_⟩
    intro c
    obtain ⟨t,ht,e⟩ := h c
    rw [← quadratic_dot,e,Complex.nonneg_iff]
    exact ⟨ht,rfl⟩
  · intro h c
    rw [quadratic_dot]
    have e := Complex.nonneg_iff.mp (h.2 c)
    exact ⟨_,e.1,Complex.ext rfl e.2.symm⟩

theorem Gram.scale {M : I → I → ℂ} (h : Gram M) {r : ℝ} (hr : 0 ≤ r) :
    Gram (fun i j => (r : ℂ) * M i j) := by
  intro c
  obtain ⟨t,ht,e⟩ := h c
  refine ⟨r * t,mul_nonneg hr ht,?_⟩
  rw [Complex.ofReal_mul,← e]
  simp only [quadratic,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem Gram.divide {M : I → I → ℂ} (h : Gram M) {r : ℝ} (hr : 0 < r) :
    Gram (fun i j => M i j / (r : ℂ)) := by
  simpa only [div_eq_mul_inv,Complex.ofReal_inv,mul_comm (r : ℂ)⁻¹] using
    h.scale (inv_pos.mpr hr).le

#print axioms PairedWords.quadratic_dot
#print axioms PairedWords.gram_iff
#print axioms PairedWords.Gram.scale
#print axioms PairedWords.Gram.divide

end PairedWords
end
