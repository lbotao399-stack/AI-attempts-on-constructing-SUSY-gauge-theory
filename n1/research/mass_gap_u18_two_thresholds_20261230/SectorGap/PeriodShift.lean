import SectorGap.PeriodSelection
import LatticeDag.Split.Fields.PLocal

/-!
# Periodic translation from fixed-word bounds

The mesh limit only needs uniformity in tests at each fixed period.
Adapted from LatticeDag.Split.Fields.Translate and PLocal
(Claude, Hope7Happiness, 054078e2c). Keep the derivative assumption.
-/

noncomputable section
namespace SectorGap.PeriodBaire
open Filter Topology Function GoT LatticeGap LatticeGap.Xi LatticeDag
open LatticeDag.Split LatticeDag.Xi LatticeDag.Compact LatticeDag.BoundsSplit

variable {P : Programme}

open scoped ContDiff

theorem shift_at {Λ : Fam} (hM : Multi Λ) {a : ℕ → ℝ} (ha : ∀ N, 0 < a N) (hl : Tendsto a atTop (𝓝 0))
    {O : Set E4} (hO : IsOpen O) {W : Set (E4 × E4)} (hW : IsOpen W)
    (hb : ∀ (k : ℕ) (V : Fin k → Label) (K : Fin k → Set E4), (∀ j, IsCompact (K j)) → (∀ j, K j ⊆ O) →
      (∀ i j, i < j → K i ×ˢ K j ⊆ W) → Boxes Λ V K)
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

theorem word_shift {X : Auxiliary P} (hP : Fixed X) (hT : TorusTranslation X) {k : ℕ} (V : Fin k → Label) (f : Fin k → Test)
    (v : E4) (h : SepP X.d (List.ofFn f)) (h' : SepP X.d (List.ofFn fun j => shiftT v (f j))) :
    ∀ᶠ i in atTop, Tendsto (fun N => famP X i N k V (fun j => shiftT v (f j)) - famP X i N k V f) atTop (𝓝 0) := by
  rw [sepP_ofFn] at h h'
  refine shift_at (multiP X) P.tr.a_pos P.tr.a_lim (isOpen_cube X.d) (isOpen_apart X.d_pos) (fun k V K hK hO hW => separated hP V hK hO hW) ?_
    V f v h.1 h.2.1 h'.2.1 h'.2.2
  intro k V K hK hO
  filter_upwards [P.tr.side_lim.eventually_ge_atTop (2 * X.d)] with i hi
  refine Eventually.of_forall fun N d f h1 h2 => ?_
  have := hT i N hi k V f d (fun _ => 0) (fun j => (h1 j).trans (hO j)) (fun j => by rw [meshVec_zero, add_zero]; exact (h2 j).trans (hO j))
  simpa only [meshVec_zero, add_zero] using this

/-- **`PeriodicLocal.translate`**, from the estimate for P. The premise on the vacuum energy and `Converges` are not used. -/
theorem translate_at {X : Auxiliary P} (hP : Fixed X) (hT : TorusTranslation X) (s : Selection P.R) {q e : ℕ → ℕ} (hq : StrictMono q)
    (he : StrictMono e) (v : E4) (l l' : Word Label) (hl : List.Forall₂ (fun p q => q.1 = p.1 ∧ ∀ x, q.2 (x + v) = p.2 x) l l')
    (h : SepP X.d (tests l)) (h' : SepP X.d (tests l')) :
    Tiny fun i N => X.corr (s.p (q i)) (s.c (e N)) l' - X.corr (s.p (q i)) (s.c (e N)) l := by
  obtain ⟨k, w, rfl⟩ : ∃ (k : ℕ) (w : Fin k → Label × Test), l = List.ofFn w := ⟨_, l.get, (List.ofFn_get l).symm⟩
  obtain ⟨w', rfl, hw⟩ := forall₂_fn w l' hl
  have e1 : w' = fun j => ((w j).1, shiftT v (w j).2) := by
    funext j
    refine Prod.ext (hw j).1 ?_
    ext x
    rw [shiftT_apply]
    have := (hw j).2 (x - v)
    rwa [sub_add_cancel] at this
  subst e1
  rw [tests, List.map_ofFn] at h h'
  exact (Tiny.of_tendsto (word_shift hP hT (fun j => (w j).1) _ v h h')).sub (s.hp.comp hq) (s.hc.comp he)

theorem locality {E : FieldNodes.Euclid P} {X : Auxiliary P} (hP : Fixed X) (hT : TorusTranslation X)
    (der : SeparatedWords P E → FieldNodes.Derivatives P E → MassZero X → NullInP X → ∀ (s : Selection P.R) (q e : ℕ → ℕ), EnergyZero (P.limit s).T → StrictMono q → StrictMono e → Converges X s q e →
      ∀ (l₁ l₂ : Word Label) (V : Label) (μ : Fin 4) (f : Test), SepP X.d (tests (l₁ ++ (V, f) :: l₂)) →
        Tiny fun i N => X.corr (s.p (q i)) (s.c (e N)) (l₁ ++ ((E.o s).der μ V, f) :: l₂) +
          X.corr (s.p (q i)) (s.c (e N)) (l₁ ++ (V, partialT μ f) :: l₂)) : PeriodicLocal X E where
  der := der
  translate s q e _ hq he _ v l l' hl h h' := translate_at hP hT s hq he v l l' hl h h'
  period s q e _ hq he _ l₁ l₂ V f f' m v hv hf h h' := by
    refine Tiny.of_tendsto ?_
    filter_upwards [((P.tr.side_lim.comp s.hp.tendsto_atTop).comp hq.tendsto_atTop).eventually_ge_atTop (2 * X.d)] with i hi
    simp only [period hT hi l₁ l₂ V f f' m v hv hf h h', sub_self]
    exact tendsto_const_nhds

#print axioms SectorGap.PeriodBaire.shift_at
#print axioms SectorGap.PeriodBaire.word_shift
#print axioms SectorGap.PeriodBaire.translate_at
#print axioms SectorGap.PeriodBaire.locality
end SectorGap.PeriodBaire
