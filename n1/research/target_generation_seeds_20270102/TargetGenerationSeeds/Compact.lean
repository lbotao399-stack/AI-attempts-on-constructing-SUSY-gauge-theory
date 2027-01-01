import TargetGenerationSeeds.Roster

/-! A frequently available bounded expansion has a limiting vector of coefficients. The choice is made before the word in which the slot will be read. -/

namespace TargetGenerationSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetGenerationWords
variable {I : Type} [Fintype I]
theorem follow {C : Type} [TopologicalSpace C] [FirstCountableTopology C]
    {K : Set C} (compact : IsCompact K) {R : ℕ → C → Prop}
    (h : ∃ᶠ n in atTop, ∃ r ∈ K, R n r) :
    ∃ r ∈ K, ∃ (t : ℕ → ℕ) (w : ℕ → C), Tendsto t atTop atTop ∧
      Tendsto w atTop (𝓝 r) ∧ ∀ n, R (t n) (w n) := by
  obtain ⟨j,g⟩ := Classical.axiomOfChoice (frequently_atTop.mp h)
  choose u mem ok using fun n => (g n).2
  obtain ⟨r,hr,s,hs,lim⟩ := compact.tendsto_subseq mem
  have grow : Tendsto j atTop atTop := tendsto_atTop_mono (fun n => (g n).1) tendsto_id
  exact ⟨r,hr,j ∘ s,u ∘ s,grow.comp hs.tendsto_atTop,lim,fun n => ok _⟩

theorem evaluate {i : ℕ → ℕ} {r : I → ℂ} {v : ℕ → I → ℂ}
    {g : ℕ → ℂ} {f : I → ℕ → ℂ} {a : ℂ} {b : I → ℂ}
    (t : Tendsto i atTop atTop) (lim : Tendsto v atTop (𝓝 r))
    (x : Tendsto g atTop (𝓝 a)) (y : ∀ j, Tendsto (f j) atTop (𝓝 (b j)))
    (e : ∀ᶠ n in atTop, g (i n) = ∑ j, v n j * f j (i n)) :
    a = ∑ j, r j * b j := by
  apply tendsto_nhds_unique_of_eventuallyEq (x.comp t)
    (tendsto_finsetSum Finset.univ (fun j _ => ((tendsto_pi_nhds.mp lim) j).mul
      ((y j).comp t)))
  exact e

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.follow
#print axioms TargetGenerationSeeds.evaluate
