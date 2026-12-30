import ParityRank.Aperture
import ParityRank.Comparison
import ParityRank.Threshold
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-! A right singular subspace from exclusion of any rank-r approximation. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver
open scoped Matrix.L2OpNorm InnerProductSpace
variable {α ι : Type} [Fintype α] [Fintype ι]
open Module
variable [DecidableEq α] [DecidableEq ι]
variable {F G : Matrix α ι ℂ} {K E : Matrix ι ι ℂ}
  {r : ℕ} {τ s w e : ℝ}
open scoped ComplexOrder

omit [DecidableEq α] in
theorem gram_frame (A : Matrix α ι ℂ) :
    ∃ U : Matrix ι ι ℂ, ∃ f : ι → ℝ, Uᴴ*U = 1 ∧ U*Uᴴ = 1 ∧ Aᴴ*A = weight U f := by
  let h := (posSemidef_conjTranspose_mul_self A).isHermitian
  exact ⟨h.eigenvectorUnitary,h.eigenvalues,unitary.coe_star_mul_self h.eigenvectorUnitary,
    unitary.coe_mul_star_self h.eigenvectorUnitary,h.spectral_theorem⟩

omit [DecidableEq α] in
theorem singular_split (A : Matrix α ι ℂ) (ht : 0 ≤ τ) :
    ∃ P : Matrix ι ι ℂ, Pᴴ = P ∧ P * P = P ∧
      (∃ W : Matrix α ι ℂ, P = Aᴴ * W) ∧ ‖A-A*P‖ ≤ τ ∧
      ∀ x, τ * ‖act P x‖ ≤ ‖act A (act P x)‖ := by
  classical
  obtain ⟨U,f,hl,hr,e⟩ := gram_frame A
  let P := slab U τ f
  have h1 : Pᴴ = P := slab_real U τ f
  have h2 : P*P = P := slab_project U hl τ f
  refine ⟨P,h1,h2,?_,?_,?_⟩
  · exact ⟨A * weight U (fun i => liftGate τ (f i)),by
      rw [← Matrix.mul_assoc,e]
      exact slab_range U hl τ f⟩
  · rw [show A-A*P = A*(1-P) by rw [Matrix.mul_sub,Matrix.mul_one]]
    apply gram_upper ht
    rw [conjTranspose_mul,conjTranspose_sub,conjTranspose_one,h1,← Matrix.mul_assoc,
      Matrix.mul_assoc _ Aᴴ,e]
    exact slab_upper U hl hr τ f
  · intro x
    rw [← compose]
    apply gram_lower _ x
    rw [conjTranspose_mul,h1,h2,← Matrix.mul_assoc,Matrix.mul_assoc _ Aᴴ,e]
    exact slab_lower U hl τ f

def visible (A : Matrix α ι ℂ) (r : ℕ) (τ : ℝ) : Prop :=
  ∃ P : Matrix ι ι ℂ, Pᴴ = P ∧ P*P = P ∧ r < P.rank ∧
    (∃ W : Matrix α ι ℂ, P = Aᴴ * W) ∧ ∀ x, τ * ‖act P x‖ ≤ ‖act A (act P x)‖

omit [DecidableEq α] in
theorem many_readings (ht : 0 ≤ τ) (h : ¬ small_rank F r τ) : visible F r τ := by
  obtain ⟨P,a,b,c,d,e⟩ := singular_split F ht
  refine ⟨P,a,b,?_,c,e⟩
  exact lt_of_not_ge fun hP => h ⟨F*P,(rank_mul_le_right _ _).trans hP,d⟩

#print axioms ParityRank.gram_frame
#print axioms ParityRank.singular_split
#print axioms ParityRank.visible
#print axioms ParityRank.many_readings

end ParityRank
end
