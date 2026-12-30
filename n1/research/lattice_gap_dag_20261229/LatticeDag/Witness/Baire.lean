import D4Bridge.TestComplete
import LatticeDag.Compact

/-!
# A family of functionals that is bounded at each point is bounded uniformly (Baire)

`Λ i N` are multilinear and continuous. For each entry there is a period from which on the numbers `Λ i N f` are bounded in `N`; the
period may depend on `f`. Then one period serves all `f`, and at each later period there is a bound by seminorms.
-/

noncomputable section
open Filter Topology Function SchwartzMap Set GoT LatticeGap
open scoped Uniformity
namespace LatticeDag.ChargeWitness

theorem not_meagre_univ {X : Type*} [TopologicalSpace X] [BaireSpace X] [Nonempty X] : ¬ IsMeagre (univ : Set X) := by
  intro h
  rw [IsMeagre, compl_univ] at h
  obtain ⟨x, hx⟩ := (dense_of_mem_residual h).nonempty
  exact hx

/-- The Baire step, on a product of closed subspaces. -/
theorem baire {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
    [(𝓤 E).IsCountablyGenerated] [CompleteSpace E] {k : ℕ} (D : Fin k → Submodule ℂ E) (hD : ∀ j, IsClosed (D j : Set E))
    (Λ : ℕ → ℕ → MultilinearMap ℂ (fun _ : Fin k => E) ℂ) (hc : ∀ i N, Continuous (Λ i N))
    (h : ∀ f : Fin k → E, (∀ j, f j ∈ D j) → ∀ᶠ i in atTop, ∃ C : ℝ, ∀ᶠ N in atTop, ‖Λ i N f‖ ≤ C) :
    ∀ᶠ i in atTop, ∃ U ∈ 𝓝 (0 : E), ∃ M : ℝ, ∀ᶠ N in atTop, ∀ f : Fin k → E, (∀ j, f j ∈ D j ∧ f j ∈ U) → ‖Λ i N f‖ ≤ M := by
  classical
  haveI : ∀ j, CompleteSpace (D j) := fun j => (hD j).completeSpace_coe
  let X := ∀ j, D j
  haveI : ∀ j, (𝓤 (D j)).IsCountablyGenerated := fun j => by
    rw [uniformity_subtype]; exact Filter.comap.isCountablyGenerated _ _
  haveI : (𝓤 X).IsCountablyGenerated := by
    rw [Pi.uniformity]
    exact Filter.iInf.isCountablyGenerated _
  haveI : BaireSpace X := by
    letI := UniformSpace.pseudoMetricSpace X
    infer_instance
  let v : X → Fin k → E := fun f j => (f j : E)
  have vc : Continuous v := continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)
  let S : ℕ → Set X := fun m => {f | ∀ i ≥ m, ∃ C : ℝ, ∀ᶠ N in atTop, ‖Λ i N (v f)‖ ≤ C}
  have cover : ⋃ m, S m = univ := eq_univ_of_forall fun f => by
    obtain ⟨m, hm⟩ := eventually_atTop.1 (h (v f) fun j => (f j).2)
    exact mem_iUnion.2 ⟨m, hm⟩
  obtain ⟨m, hm⟩ : ∃ m, ¬ IsMeagre (S m) := by
    by_contra q
    push_neg at q
    have := isMeagre_iUnion q
    rw [cover] at this
    exact not_meagre_univ this
  refine eventually_atTop.2 ⟨m, fun i hi => ?_⟩
  let F : ℕ → Set X := fun n => {f | ∀ N ≥ n, ‖Λ i N (v f)‖ ≤ n}
  have Fc : ∀ n, IsClosed (F n) := fun n => by
    have : F n = ⋂ N, ⋂ _ : N ≥ n, {f | ‖Λ i N (v f)‖ ≤ n} := by ext; simp [F]
    rw [this]
    exact isClosed_iInter fun N => isClosed_iInter fun _ => isClosed_le ((hc i N).comp vc).norm continuous_const
  have sub : S m ⊆ ⋃ n, F n := fun f hf => by
    obtain ⟨C, hC⟩ := hf i hi
    obtain ⟨n, hn⟩ := eventually_atTop.1 hC
    obtain ⟨a, ha⟩ := exists_nat_ge C
    refine mem_iUnion.2 ⟨max n a, fun N hN => (hn N (le_trans (le_max_left _ _) hN)).trans (ha.trans ?_)⟩
    exact_mod_cast le_max_right n a
  obtain ⟨n, f0, hf0⟩ : ∃ n, (interior (F n)).Nonempty := by
    by_contra q0
    have q : ∀ n, interior (F n) = ∅ := fun n => not_nonempty_iff_eq_empty.1 fun h => q0 ⟨n, h⟩
    refine hm (IsMeagre.mono (isMeagre_iUnion fun n => ?_) sub)
    rw [isMeagre_iff_countable_union_isNowhereDense]
    exact ⟨{F n}, by simpa using (Fc n).isNowhereDense_iff.2 (q n), countable_singleton _, by simp⟩
  -- a product neighbourhood of `f0`
  have nb : ∃ U ∈ 𝓝 (0 : E), ∀ g : X, (∀ j, (g j : E) - f0 j ∈ U) → g ∈ F n := by
    have h1 := mem_interior_iff_mem_nhds.1 hf0
    rw [nhds_pi, Filter.mem_pi] at h1
    obtain ⟨I, fI, t, ht, hs⟩ := h1
    have h2 : ∀ j, ∃ U ∈ 𝓝 (0 : E), ∀ g : D j, (g : E) - f0 j ∈ U → g ∈ t j := fun j => by
      obtain ⟨W, hW, hWt⟩ := mem_nhds_induced _ _ _ |>.1 (ht j)
      refine ⟨(fun y => y + (f0 j : E)) ⁻¹' W, ?_, fun g hg => hWt ?_⟩
      · refine (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds ?_
        simpa using hW
      · simpa using hg
    choose U hU hU' using h2
    exact ⟨⋂ j, U j, (iInter_mem).2 hU, fun g hg => hs fun j _ => hU' j _ (mem_iInter.1 (hg j) j)⟩
  obtain ⟨U, hU, hUF⟩ := nb
  refine ⟨U, hU, ∑ _s : Finset (Fin k), (n : ℝ), eventually_atTop.2 ⟨n, fun N hN f hf => ?_⟩⟩
  have e : f = (fun j => f j + (f0 j : E)) + fun j => (-1 : ℂ) • (f0 j : E) := by funext j; simp
  rw [e, MultilinearMap.map_add_univ]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  let g : X := fun j => if j ∈ s then ⟨f j + (f0 j : E), (D j).add_mem (hf j).1 (f0 j).2⟩ else f0 j
  have hg : g ∈ F n := hUF g fun j => by
    by_cases js : j ∈ s
    · simpa [g, js] using (hf j).2
    · simpa [g, js] using mem_of_mem_nhds hU
  have e2 : s.piecewise (fun j => f j + (f0 j : E)) (fun j => (-1 : ℂ) • (f0 j : E)) =
      sᶜ.piecewise (fun j => (-1 : ℂ) • v g j) (v g) := by
    funext j
    by_cases js : j ∈ s <;> simp [g, v, js]
  rw [e2, MultilinearMap.map_piecewise_smul]
  simpa using hg N hN

end LatticeDag.ChargeWitness
