import RkData

/-! Lower semicontinuity works at every rank, including rank zero. -/
noncomputable section
open Filter Topology Module
namespace SectorRank
variable {V W : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ V]

theorem rank_lower {G : V →ₗ[ℂ] W} {g : ℕ → V →ₗ[ℂ] W}
    (h : ∀ v, Tendsto (fun q => g q v) atTop (𝓝 (G v))) :
    ∀ᶠ q in atTop, finrank ℂ (LinearMap.range G) ≤ finrank ℂ (LinearMap.range (g q)) := by
  let b := finBasis ℂ (LinearMap.range G)
  have pre : ∀ i, ∃ x, G x = (b i : W) := fun i => (b i).property
  choose v hv using pre
  have hb : LinearIndependent ℂ (fun i => (b i : W)) :=
    b.linearIndependent.map' (LinearMap.range G).subtype (Submodule.ker_subtype (LinearMap.range G))
  have lim : Tendsto (fun q i => g q (v i)) atTop (𝓝 (fun i => (b i : W))) :=
    tendsto_pi_nhds.mpr fun i => (hv i) ▸ h (v i)
  filter_upwards [lim.eventually hb.eventually] with q hq
  have hi : LinearIndependent ℂ (fun i => (g q).rangeRestrict (v i)) :=
    LinearIndependent.of_comp (v := fun i => (g q).rangeRestrict (v i))
      (LinearMap.range (g q)).subtype hq
  simpa using hi.fintype_card_le_finrank

theorem kernel_upper {G : V →ₗ[ℂ] W} {g : ℕ → V →ₗ[ℂ] W}
    (h : ∀ v, Tendsto (fun q => g q v) atTop (𝓝 (G v))) :
    ∀ᶠ q in atTop, finrank ℂ (LinearMap.ker (g q)) ≤ finrank ℂ (LinearMap.ker G) := by
  filter_upwards [rank_lower h] with q hq
  have a := G.finrank_range_add_finrank_ker
  have b := (g q).finrank_range_add_finrank_ker
  omega

#print axioms SectorRank.rank_lower
#print axioms SectorRank.kernel_upper
end SectorRank
