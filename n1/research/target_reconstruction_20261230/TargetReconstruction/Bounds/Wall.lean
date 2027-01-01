import TargetReconstruction.Bounds.Nodes
import TargetReconstruction.Periodic.ChainRefine
import TargetReconstruction.Periodic.PointSupport
import TargetReconstruction.Periodic.WordNExpand

/-! # Bounds for disjoint supports across cell walls -/

namespace TargetReconstruction.Bounds
open Filter Paper TargetReconstruction.Periodic
open scoped Topology SchwartzMap
noncomputable section

namespace Wall
variable {V : Type} {d : ℕ → ℝ} {S : ℕ → Word V → ℂ} {a ℓ : ℝ}

/-- One margin works for all pairs and all sufficiently long periods. -/
theorem margin {w : Word V} (hw : Disjoined w) (hd : Tendsto d atTop atTop)
    (hℓ : 0 < ℓ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ (w.length + 1) * (4 * a) ≤ ℓ ∧
      ∀ᶠ m in atTop, Nice (d m) a w := by
  have gaps : ∀ᶠ a : ℝ in 𝓝[>] 0, w.Pairwise (Chain.Sep a) := by
    simp only [List.pairwise_iff_get, eventually_all]
    intro i j hij
    obtain ⟨r, hr, hdis⟩ := (List.pairwise_iff_get.mp hw.2 i j hij).exists_thickenings
      (hw.1 _ (List.get_mem w i)).isCompact (isClosed_tsupport _)
    filter_upwards [Ioo_mem_nhdsGT hr] with a ha
    intro x hx y hy
    rw [← dist_eq_norm]
    exact le_of_not_gt fun h => Set.disjoint_left.mp hdis
      (Metric.self_subset_thickening hr _ hx)
      (Metric.mem_thickening_iff.mpr ⟨y, hy, h.trans ha.2⟩)
  have hp : 0 < min 1 (ℓ / (4 * ((w.length : ℝ) + 1))) := by positivity
  obtain ⟨a, hs, ha, ha'⟩ := (gaps.and (Ioo_mem_nhdsGT hp)).exists
  obtain ⟨ha1, hq⟩ := lt_min_iff.mp ha'
  refine ⟨a, ha, ha1.le, ?_, ?_⟩
  · have := (lt_div_iff₀ (by positivity)).mp hq
    linarith
  · have inside : ∀ᶠ m in atTop, ∀ i : Fin w.length,
        ∀ x ∈ tsupport (w.get i).2, ∀ μ, |x μ| ≤ d m / 2 - a := by
      refine eventually_all.mpr fun i => ?_
      obtain ⟨C, hC⟩ := (hw.1 _ (List.get_mem w i)).isCompact.isBounded.exists_norm_le
      filter_upwards [hd.eventually (eventually_ge_atTop (2 * (C + a)))] with m hm x hx μ
      have h : |x μ| ≤ ‖x‖ := PiLp.norm_apply_le x μ
      exact h.trans ((hC x hx).trans (by linarith))
    filter_upwards [inside] with m hm
    refine ⟨fun p hp => ?_, hs⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem hp
    exact hm i

def Bounded (S : ℕ → Word V → ℂ) (w : Word V) : Prop :=
  ∃ B : ℝ, ∀ᶠ m in atTop, ‖S m w‖ ≤ B

variable [AddCommGroup V] [Module ℂ V] {o : Ops V}

/-- Move the whole word once, keeping the same margin in every cell. -/
theorem small (s : PeriodicLaws o d S) (hℓ : 0 < ℓ) (cells : CellBound ℓ S)
    (ha : 0 < a) (ha1 : a ≤ 1) {w : Word V} (hq : (w.length + 1) * (4 * a) ≤ ℓ)
    (near : ∀ p ∈ w, Chain.Near a p) (hw : ∀ᶠ m in atTop, Nice (d m) a w) :
    Bounded S w := by
  classical
  obtain ⟨C, hC⟩ := cells
  obtain ⟨y, -, hy⟩ := Chain.place (u := w) (v := []) (by rw [List.append_nil])
    hℓ ha (le_refl a) hq (by simpa using near) 0 0
  simp only [back, List.map_nil, List.append_nil] at hy
  let κ : (Fin 4 → ℤ) → Kind V := fun _ => ⟨(w.map Prod.fst).toFinset, a⟩
  let c : V × Test → Fin 4 → ℤ := fun p => Chain.cellOf ℓ (tsupport p.2)
  have placed : InCells ℓ κ c (w.map (Chain.move (-y))) := by
    refine ⟨?_, fun _ _ => ⟨ha, ha1⟩, fun p hp => Chain.sub_cellOf hℓ ha (hy p hp).1, ?_⟩
    · intro p hp
      obtain ⟨q, hq', he, -⟩ := (hy p hp).2
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hq', he.symm⟩)
    · obtain ⟨m, hm⟩ := hw.exists
      refine List.pairwise_map.mpr (hm.sep.imp ?_)
      intro p q hpq _ x hx z hz
      have h := hpq _ (Chain.shift_supp hx) _ (Chain.shift_supp hz)
      rwa [sub_sub_sub_cancel_right] at h
  refine ⟨C.factors κ c (w.map (Chain.move (-y))), ?_⟩
  filter_upwards [hw, hC κ c _ placed] with m hm hb
  rw [← s.translation m (-y) w (w.map (Chain.move (-y))) (WordN.sep ha hm)
    (Point.moved (-y) w)]
  exact hb

/-- Add bounds in a single slot, keeping partial sums in the original support. -/
theorem slotSum (s : PeriodicLaws o d S) (ha : 0 < a)
    {u w : Word V} {v : V} {f : Test}
    (hw : ∀ᶠ m in atTop, Nice (d m) a (u ++ (v, f) :: w))
    {n : ℕ} (g : Fin n → Test) (hg : ∀ i, tsupport (g i) ⊆ tsupport f)
    (hb : ∀ i, Bounded S (u ++ (v, g i) :: w)) (I : Finset (Fin n)) :
    tsupport (⇑(∑ i ∈ I, g i)) ⊆ tsupport f ∧
      Bounded S (u ++ (v, ∑ i ∈ I, g i) :: w) := by
  have sep {m : ℕ} (hm : Nice (d m) a (u ++ (v, f) :: w))
      {t : Test} (ht : tsupport t ⊆ tsupport f) :
      Separate (d m) (u ++ (v, t) :: w) :=
    WordN.sep ha (WordN.nice_slot hm ht)
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have hz : tsupport (⇑(0 : Test)) ⊆ tsupport f := by simp [tsupport, FunLike.coe_zero]
    refine ⟨hz, 0, ?_⟩
    filter_upwards [hw] with m hm
    rw [WordN.test_zero s (sep hm hz), norm_zero]
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    obtain ⟨B, hB⟩ := hb i
    obtain ⟨hs, B', hB'⟩ := ih
    refine ⟨Chain.tsupport_sum (hg i) hs, B + B', ?_⟩
    filter_upwards [hw, hB, hB'] with m hm h1 h2
    have he := s.linear_test m u w 1 v _ _ (sep hm (hg i)) (sep hm hs)
    rw [one_smul, one_mul] at he
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- It suffices to bound words with one small piece in each slot. -/
theorem reduce (sp : SplitNode) (s : PeriodicLaws o d S) (ha : 0 < a) (ha1 : a ≤ 1)
    {w : Word V} (hw : ∀ᶠ m in atTop, Nice (d m) a w)
    (bound : ∀ w' : Word V, w'.length = w.length → (∀ p ∈ w', Chain.Near a p) →
      (∀ᶠ m in atTop, Nice (d m) a w') → Bounded S w') : Bounded S w := by
  let P : Word V → Prop := fun l => (∀ᶠ m in atTop, Nice (d m) a l) → Bounded S l
  refine Chain.refine_word P (Chain.Near a) ?_ w [] (fun w' h => ?_) hw
  · rintro u ⟨v, f⟩ t step hn
    obtain ⟨m, hm⟩ := hn.exists
    have hc := (WordN.apart ha hm).1 (v, f) (by simp)
    obtain ⟨_, _, _, _, cut⟩ := sp 0
    obtain ⟨n, b, g, he, hg, -⟩ := cut f hc a ha ha1
    have hb (i : Fin n) : Bounded S (u ++ (v, g i) :: t) :=
      step (v, g i) ⟨b i, (hg i).2⟩ (hg i).1
        (hn.mono fun _ h => WordN.nice_slot h (hg i).1)
    rw [he]
    exact (slotSum s ha hn g (fun i => (hg i).1) hb Finset.univ).2
  · refine bound w' h.length_eq.symm ?_
    intro p hp
    obtain ⟨i, rfl⟩ := List.get_of_mem hp
    exact (h.get (by rw [h.length_eq]; exact i.isLt) i.isLt).1

end Wall

/-- Bounds inside cells imply eventual bounds for every disjoined word. -/
theorem wallNode : WallNode := by
  intro sp V _ _ o d S s ℓ hℓ cells w hw
  obtain ⟨a, ha, ha1, hq, hn⟩ := Wall.margin hw s.periods hℓ
  refine Wall.reduce sp s ha ha1 hn fun w' len => ?_
  exact Wall.small s hℓ cells ha ha1 (by rwa [len])

end
end TargetReconstruction.Bounds
