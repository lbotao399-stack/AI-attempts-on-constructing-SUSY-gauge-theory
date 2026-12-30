import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.NormedSpace.Multilinear.Basic

/-!
# Pointwise bounds with two successive cutoffs

The threshold on the inner cutoff can depend on the whole tuple of
tests. A set with the Baire property admits simultaneous translations
of any fixed finite pattern. Use all corners of a multilinear difference.
-/

noncomputable section
namespace SectorGap.PeriodBaire
open Filter Topology Set
open scoped Uniformity

theorem patterns {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [BaireSpace X] (S : ℕ → Set X)
    (meas : ∀ n, BaireMeasurableSet (S n)) (cover : ∀ x, ∃ n, x ∈ S n) :
    ∃ n, ∃ U ∈ 𝓝 (0 : X), ∀ (A : Type) [Finite A] (g : A → X),
      (∀ a, g a ∈ U) → ∃ y, ∀ a, y + g a ∈ S n := by
  choose O op eq using fun n => (meas n).residualEq_isOpen
  have good : ∀ᶠ x in residual X, ∀ n, (x ∈ S n) = (x ∈ O n) :=
    eventually_countable_forall.2 eq
  obtain ⟨x, hx⟩ := (dense_of_mem_residual good).nonempty
  obtain ⟨n, hn⟩ := cover x
  have xo : x ∈ O n := (hx n).mp hn
  refine ⟨n, (fun u => x + u) ⁻¹' O n, ?_, ?_⟩
  · exact (op n |>.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa using xo)
  intro A _ g hg
  have G : ∀ᶠ y in residual X, ∀ a, (y + g a ∈ S n) = (y + g a ∈ O n) := by
    refine eventually_countable_forall.2 fun a => ?_
    let e := Homeomorph.addRight (g a)
    exact (tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually (eq n)
  have U : ∀ᶠ y in 𝓝 x, ∀ a, y + g a ∈ O n := by
    refine eventually_all.2 fun a => ?_
    exact (op n |>.preimage (continuous_id.add continuous_const)).mem_nhds (hg a)
  obtain ⟨y, hy, hu⟩ := (dense_of_mem_residual G).inter_nhds_nonempty U
  exact ⟨y, fun a => (hy a).mpr (hu a)⟩


/-- The bound on each tuple starts at an outer index which may depend
on the tuple. The inner index may depend on the tuple and outer index. -/
theorem array {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [BaireSpace X] (F : ℕ → ℕ → X → ℂ)
    (hc : ∀ i N, Continuous (F i N))
    (hb : ∀ x, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖F i N x‖ ≤ C) :
    ∃ n : ℕ, ∃ U ∈ 𝓝 (0 : X), ∀ (A : Type) [Finite A] (g : A → X),
      (∀ a, g a ∈ U) → ∃ y, ∀ i ≥ n, ∀ᶠ N in atTop, ∀ a, ‖F i N (y + g a)‖ ≤ n := by
  let S : ℕ → Set X := fun n => {x | ∀ i ≥ n, ∀ᶠ N in atTop, ‖F i N x‖ ≤ n}
  have meas : ∀ n, BaireMeasurableSet (S n) := fun n => by
    have eq : S n = ⋂ i, ⋂ _ : i ≥ n, ⋃ p, ⋂ N, ⋂ _ : N ≥ p, {x | ‖F i N x‖ ≤ n} := by
      ext x
      simp only [S, mem_setOf_eq, mem_iInter, mem_iUnion, eventually_atTop]
    rw [eq]
    refine .iInter fun i => .iInter fun _ => .iUnion fun p => .iInter fun N => .iInter fun _ => ?_
    exact ((isClosed_le (hc i N).norm continuous_const).isOpen_compl.baireMeasurableSet).of_compl
  have cover : ∀ x, ∃ n, x ∈ S n := fun x => by
    obtain ⟨C, hC⟩ := hb x
    obtain ⟨m, hm⟩ := eventually_atTop.1 hC
    obtain ⟨k, hk⟩ := exists_nat_ge C
    exact ⟨max m k, fun i hi => (hm i ((le_max_left _ _).trans hi)).mono fun _ h =>
      h.trans (hk.trans (Nat.cast_le.mpr (le_max_right _ _)))⟩
  obtain ⟨n, U, hU, tr⟩ := patterns S meas cover
  refine ⟨n, U, hU, ?_⟩
  intro A _ g hg
  obtain ⟨y, hy⟩ := tr A g hg
  exact ⟨y, fun i hi => eventually_all.2 fun a => hy a i hi⟩


/-- Unlike the first Baire step in LatticeDag.Witness.Baire, here
the neighbourhood and constant are uniform in the outer period and
the inner cutoff is allowed to depend on the tuple. The subspace and
multilinear difference arguments follow that file (Claude, Hope7Happiness). -/
theorem uniform {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [(𝓤 E).IsCountablyGenerated] [CompleteSpace E]
    {k : ℕ} (D : Fin k → Submodule ℂ E) (hD : ∀ j, IsClosed (D j : Set E))
    (Λ : ℕ → ℕ → MultilinearMap ℂ (fun _ : Fin k => E) ℂ) (hc : ∀ i N, Continuous (Λ i N))
    (hb : ∀ f : Fin k → E, (∀ j, f j ∈ D j) → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖Λ i N f‖ ≤ C) :
    ∃ U ∈ 𝓝 (0 : E), ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in atTop,
      ∀ f : Fin k → E, (∀ j, f j ∈ D j ∧ f j ∈ U) → ∀ᶠ N in atTop, ‖Λ i N f‖ ≤ M := by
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
  obtain ⟨n, U, hU, trans⟩ := array (fun i N f => Λ i N (v f)) (fun i N => (hc i N).comp vc)
    (fun x => hb (v x) fun j => (x j).2)
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨I, _, t, ht, hs⟩ := hU
  have lift : ∀ j, ∃ V ∈ 𝓝 (0 : E), ∀ g : D j, (g : E) ∈ V → g ∈ t j := by
    intro j
    obtain ⟨W, hW, hWt⟩ := mem_nhds_induced _ _ _ |>.1 (ht j)
    exact ⟨W, hW, fun g hg => hWt hg⟩
  choose V hV sub using lift
  refine ⟨⋂ j, V j, iInter_mem.2 hV, ∑ _s : Finset (Fin k), (n : ℝ),
    Finset.sum_nonneg fun s _ => Nat.cast_nonneg _, eventually_atTop.2 ⟨n, ?_⟩⟩
  intro i hi f hf
  let g : Finset (Fin k) → X := fun s j => if j ∈ s then ⟨f j, (hf j).1⟩ else 0
  have hg : ∀ s, g s ∈ U := by
    refine fun s => hs fun j _ => ?_
    by_cases js : j ∈ s
    · exact sub j _ (by simpa only [g, if_pos js] using mem_iInter.1 (hf j).2 j)
    · simpa [g, js] using mem_of_mem_nhds (ht j)
  obtain ⟨y, hy⟩ := trans _ g hg
  filter_upwards [hy i hi] with N hN
  have e : f = (fun j => v y j + f j) + fun j => (-1 : ℂ) • v y j := by
    funext j
    simp [add_assoc, add_comm]
  rw [e, MultilinearMap.map_add_univ]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  have corner : s.piecewise (fun j => v y j + f j) (fun j => (-1 : ℂ) • v y j) =
      sᶜ.piecewise (fun j => (-1 : ℂ) • v (y + g s) j) (v (y + g s)) := by
    funext j
    have val : v (y + g s) j = v y j + (g s j : E) := rfl
    by_cases js : j ∈ s <;> simp [g, js, val]
  rw [corner, MultilinearMap.map_piecewise_smul]
  simpa using hN s

#print axioms SectorGap.PeriodBaire.uniform
#print axioms SectorGap.PeriodBaire.array
#print axioms SectorGap.PeriodBaire.patterns
end SectorGap.PeriodBaire
