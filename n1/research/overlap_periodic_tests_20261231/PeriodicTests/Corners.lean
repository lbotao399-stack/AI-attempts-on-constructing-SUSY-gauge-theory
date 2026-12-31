import PeriodicTests.Closure

/-! Finitely many corners allow moving the bounded set to zero without a uniform inner cutoff. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace PeriodicTests

open Set

variable {k : ℕ} (D : Fin k → Submodule ℂ Test)

/-- Adapt the product neighbourhood construction in LatticeDag.Witness.Baire.
Here the inner tail index depends on the corner. -/
theorem center_box {S : Set (BoxSpace D)} (hi : (interior S).Nonempty) :
    ∃ U ∈ 𝓝 (0 : Test), ∀ (Λ : ℕ → MultilinearMap ℂ (fun _ : Fin k => Test) ℂ) (M : ℝ),
      (∀ x ∈ S, ∀ᶠ N in atTop, ‖Λ N (unpack D x)‖ ≤ M) →
      ∀ f : Fin k → Test, (∀ j, f j ∈ D j ∧ f j ∈ U) →
      ∀ᶠ N in atTop, ‖Λ N f‖ ≤ ∑ _s : Finset (Fin k), M := by
  classical
  obtain ⟨f0, hf0⟩ := hi
  have nb : ∃ U ∈ 𝓝 (0 : Test), ∀ g : BoxSpace D, (∀ j, (g j : Test) - f0 j ∈ U) → g ∈ S := by
    have h1 := mem_interior_iff_mem_nhds.1 hf0
    rw [nhds_pi, Filter.mem_pi] at h1
    obtain ⟨I, fI, t, ht, hs⟩ := h1
    have h2 : ∀ j, ∃ U ∈ 𝓝 (0 : Test), ∀ g : D j, (g : Test) - f0 j ∈ U → g ∈ t j := fun j => by
      obtain ⟨W, hW, hWt⟩ := mem_nhds_induced _ _ _ |>.1 (ht j)
      refine ⟨(fun y => y + (f0 j : Test)) ⁻¹' W, ?_, fun g hg => hWt ?_⟩
      · refine (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds ?_
        simpa using hW
      · simpa using hg
    choose U hU hU' using h2
    exact ⟨⋂ j, U j, (iInter_mem).2 hU, fun g hg => hs fun j _ => hU' j _ (mem_iInter.1 (hg j) j)⟩
  obtain ⟨U, hU, hUF⟩ := nb
  refine ⟨U, hU, fun Λ M h f hf => ?_⟩
  have e : f = (fun j => f j + (f0 j : Test)) + fun j => (-1 : ℂ) • (f0 j : Test) := by funext j; simp
  have per (s : Finset (Fin k)) : ∀ᶠ N in atTop,
      ‖Λ N (s.piecewise (fun j => f j + (f0 j : Test)) (fun j => (-1 : ℂ) • (f0 j : Test)))‖ ≤ M := by
    let g : BoxSpace D := fun j => if j ∈ s then ⟨f j + (f0 j : Test), (D j).add_mem (hf j).1 (f0 j).2⟩ else f0 j
    have hg : g ∈ S := hUF g fun j => by
      by_cases js : j ∈ s
      · simpa [g, js] using (hf j).2
      · simpa [g, js] using mem_of_mem_nhds hU
    have e2 : s.piecewise (fun j => f j + (f0 j : Test)) (fun j => (-1 : ℂ) • (f0 j : Test)) =
        sᶜ.piecewise (fun j => (-1 : ℂ) • unpack D g j) (unpack D g) := by
      funext j
      by_cases js : j ∈ s <;> simp [g, unpack, js]
    filter_upwards [h g hg] with N hb
    rw [e2, MultilinearMap.map_piecewise_smul]
    simpa using hb
  filter_upwards [eventually_all.mpr per] with N hn
  rw [e, MultilinearMap.map_add_univ]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => hn s)

end PeriodicTests

#print axioms PeriodicTests.center_box
