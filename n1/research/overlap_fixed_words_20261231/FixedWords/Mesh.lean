import FixedWords.Windows
import LatticeDag.Split.Fields.Translate

/-! For the lattice-to-real shift use only the fixed-period order in LatticeDag.Split.Fields.Translate, lines 141–184. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open LatticeDag.Split LatticeGap.Xi LatticeDag.Xi

/-- **Invariance under the mesh gives invariance under all translations in the limit of the cutoff.** -/
theorem window_shift {Λ : Fam} (hM : Multi Λ) {a : ℕ → ℝ} (ha : ∀ N, 0 < a N) (hl : Tendsto a atTop (𝓝 0))
    {O : Set E4} (hO : IsOpen O) {W : Set (E4 × E4)} (hW : IsOpen W)
    (hb : ∀ (k : ℕ) (V : Fin k → Label) (K : Fin k → Set E4), (∀ j, IsCompact (K j)) → (∀ j, K j ⊆ O) →
      (∀ i j, i < j → K i ×ˢ K j ⊆ W) → Windows Λ V K)
    (hinv : ∀ (k : ℕ) (V : Fin k → Label) (K : Fin k → Set E4), (∀ j, IsCompact (K j)) → (∀ j, K j ⊆ O) → ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      ∀ (d : Fin 4 → ℤ) f, InBox K f → InBox K (fun j => shiftT (meshVec (a N) d) (f j)) →
        Λ i N k V (fun j => shiftT (meshVec (a N) d) (f j)) = Λ i N k V f)
    {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) (v : E4) (hc : ∀ j, HasCompactSupport (f j))
    (h1 : ∀ j, tsupport (f j) ⊆ O) (h2 : ∀ j, tsupport (shiftT v (f j)) ⊆ O)
    (h3 : ∀ i j, i < j → tsupport (shiftT v (f i)) ×ˢ tsupport (shiftT v (f j)) ⊆ W) :
    ∀ᶠ i in atTop, Tendsto (fun N => Λ i N k V (fun j => shiftT v (f j)) - Λ i N k V f) atTop (𝓝 0) := by
  classical
  have cc : ∀ j, IsCompact (tsupport (shiftT v (f j))) := fun j => by
    rw [tsupport_shiftT]
    exact (Homeomorph.subRight v).isClosedEmbedding.isCompact_preimage (hc j).isCompact
  obtain ⟨s, b1, b2, b3⟩ := exists_boxes cc hO h2 hW h3
  obtain ⟨d, hd⟩ := exists_mesh ha hl v
  -- a box that contains the supports before and after
  let K' : Fin k → Set E4 := fun j => blob (s j) ∪ tsupport (f j)
  have hu : Tendsto (fun N => meshVec (a N) (d N) - v) atTop (𝓝 0) := by simpa using hd.sub_const v
  have comp : ∀ u w (g : Test), shiftT u (shiftT w g) = shiftT (u + w) g := fun u w g => by
    ext x; simp only [shiftT_apply]; congr 1; abel
  have e1 : ∀ N j, shiftT (meshVec (a N) (d N)) (f j) = shiftT (meshVec (a N) (d N) - v) (shiftT v (f j)) := fun N j => by
    rw [comp, sub_add_cancel]
  have near : ∀ᶠ N in atTop, InBox (fun j => blob (s j)) fun j => shiftT (meshVec (a N) (d N)) (f j) := by
    refine Filter.eventually_all.2 fun j => ?_
    obtain ⟨δ, hδ, hh⟩ := (cc j).exists_thickening_subset_open isOpen_interior (b1 j)
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.1 hu).eventually_lt_const hδ] with N hN
    rw [e1, tsupport_shiftT]
    refine fun x hx => interior_subset (hh (Metric.mem_thickening_iff.2 ⟨_, hx, ?_⟩))
    rwa [dist_eq_norm, sub_sub_cancel]
  obtain ⟨A, t, hA, hB⟩ := hb k V _ (fun j => blob_compact (s j)) b2 b3
  filter_upwards [hB, hinv k V K' (fun j => (blob_compact _).union (hc j).isCompact) fun j => Set.union_subset (b2 j) (h1 j)] with i hB hi
  obtain ⟨-, C, u, hC, hB⟩ := hB
  have c := close hM hC hB near (fun j => (b1 j).trans interior_subset) (fun j p => by
    simp only [e1]
    exact shift_close (cc j) hu p)
  have := c.neg
  rw [neg_zero] at this
  refine this.congr' ?_
  filter_upwards [hi, near] with N hN hn
  rw [hN (d N) f (fun j => Set.subset_union_right) (fun j => (hn j).trans Set.subset_union_left)]
  ring

end FixedWords

#print axioms FixedWords.window_shift
