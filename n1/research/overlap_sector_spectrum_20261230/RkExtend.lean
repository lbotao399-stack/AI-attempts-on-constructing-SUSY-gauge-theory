import RkData

/-! Transfer convergence from basis columns to all test vectors. -/
noncomputable section
open Filter Topology Module
namespace SectorRank
variable {V W ι : Type} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup W]
    [NormedSpace ℂ W] [Fintype ι]

theorem pointwise_of_basis (b : Basis ι ℂ V) {G : V →ₗ[ℂ] W} {g : ℕ → V →ₗ[ℂ] W}
    (h : ∀ j, Tendsto (fun q => g q (b j)) atTop (𝓝 (G (b j)))) :
    ∀ v, Tendsto (fun q => g q v) atTop (𝓝 (G v)) := by
  intro v
  rw [← b.sum_repr v]
  simp only [map_sum, map_smul]
  exact tendsto_finset_sum _ fun j _ => (h j).const_smul _

#print axioms SectorRank.pointwise_of_basis
end SectorRank
