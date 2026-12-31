import PeriodicTests.Inner

/-! A second category argument. An open set admits a bound uniform in the period after the inner limit. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace PeriodicTests

open Set
open scoped Uniformity

theorem baire_complete (Y : Type*) [UniformSpace Y] [CompleteSpace Y]
    [(𝓤 Y).IsCountablyGenerated] : BaireSpace Y := by
  letI := UniformSpace.pseudoMetricSpace Y
  infer_instance

theorem thick {Y : Type*} [TopologicalSpace Y] [BaireSpace Y] [Nonempty Y]
    (S : ℕ → Set Y) (cover : ⋃ m, S m = univ) :
    ∃ m, (interior (closure (S m))).Nonempty := by
  by_contra h
  have m : ∀ n, IsMeagre (S n) := by
    intro n
    have empty : interior (closure (S n)) = ∅ :=
      not_nonempty_iff_eq_empty.mp fun q => h ⟨n, q⟩
    refine IsMeagre.mono ?_ (subset_closure (s := S n))
    rw [isMeagre_iff_countable_union_isNowhereDense]
    exact ⟨{closure (S n)}, by simpa using isClosed_closure.isNowhereDense_iff.mpr empty,
      countable_singleton _, by simp⟩
  have bad := isMeagre_iUnion m
  rw [cover] at bad
  exact not_meagre_univ bad

variable {k : ℕ} (D : Fin k → Submodule ℂ Test)

theorem outer_box (hD : ∀ j, IsClosed (D j : Set Test))
    (Λ : ℕ → ℕ → MultilinearMap ℂ (fun _ : Fin k => Test) ℂ)
    (h : BoundedReadings D Λ) (b : ∀ᶠ i in atTop, InnerBound D Λ i) :
    ∃ S : Set (BoxSpace D), (interior S).Nonempty ∧ ∃ M : ℝ, ∀ᶠ i in atTop,
      ∀ x ∈ S, ∀ᶠ N in atTop, ‖Λ i N (unpack D x)‖ ≤ M := by
  classical
  haveI : ∀ j, CompleteSpace (D j) := fun j => (hD j).completeSpace_coe
  haveI : ∀ j, (𝓤 (D j)).IsCountablyGenerated := fun j => by
    rw [uniformity_subtype]; exact Filter.comap.isCountablyGenerated _ _
  haveI : (𝓤 (BoxSpace D)).IsCountablyGenerated := by
    rw [Pi.uniformity]
    exact Filter.iInf.isCountablyGenerated _
  haveI : BaireSpace (BoxSpace D) := baire_complete (BoxSpace D)
  let S : ℕ → Set (BoxSpace D) := fun m => {x | ∀ i ≥ m, ∀ᶠ N in atTop, ‖Λ i N (unpack D x)‖ ≤ m}
  have cover : ⋃ m, S m = univ := eq_univ_of_forall fun x => by
    obtain ⟨C, hC⟩ := h (unpack D x) fun j => (x j).2
    obtain ⟨a, ha⟩ := eventually_atTop.mp hC
    obtain ⟨r, hr⟩ := exists_nat_ge C
    have hmax : C ≤ (max a r : ℕ) := hr.trans (by exact_mod_cast le_max_right a r)
    exact mem_iUnion.mpr ⟨max a r, fun i hi =>
      (ha i ((le_max_left _ _).trans hi)).mono fun _ hN => hN.trans hmax⟩
  obtain ⟨m, hm⟩ := thick S cover
  refine ⟨closure (S m), hm, m + (1 : ℝ), ?_⟩
  filter_upwards [b, eventually_ge_atTop m] with i bi hi x hx
  exact inner_closure D Λ bi (S := S m) (fun _ hy => hy i hi) hx

end PeriodicTests

#print axioms PeriodicTests.baire_complete
#print axioms PeriodicTests.thick
#print axioms PeriodicTests.outer_box
