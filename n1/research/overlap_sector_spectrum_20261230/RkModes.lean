import RkColumns

/-! Independence persists in any Hilbert space realizing the nearby Gram matrix. -/
noncomputable section
open Module Filter Topology
open scoped InnerProductSpace
namespace SectorRank
variable {E H ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

theorem eventual_independent {v : ι → E} {y : ℕ → ι → H}
    (h : LinearIndependent ℂ v)
    (lim : ∀ i j, Tendsto (fun q => ⟪y q i,y q j⟫_ℂ) atTop (𝓝 ⟪v i,v j⟫_ℂ)) :
    ∀ᶠ q in atTop, LinearIndependent ℂ (y q) := by
  have l : Tendsto (fun q => columns (y q)) atTop (𝓝 (columns v)) :=
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun i => lim i j
  exact (l.eventually (columns_independent.mpr h).eventually).mono
    fun q hq => columns_independent.mp hq

theorem infinite_of_all_sizes
    (h : ∀ n : ℕ, ∃ v : Fin n → H, LinearIndependent ℂ v) :
    ¬ FiniteDimensional ℂ H := by
  intro hd
  obtain ⟨v,hv⟩ := h (finrank ℂ H + 1)
  simpa using hv.fintype_card_le_finrank

#print axioms SectorRank.eventual_independent
#print axioms SectorRank.infinite_of_all_sizes
end SectorRank
