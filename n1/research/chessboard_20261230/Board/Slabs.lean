import Board.Mixed

/-!
# A chain of one field between two words

`slabs e W W' g k` are `k` copies of one field and its reflection at the times `e, 3e, 5e, …`. Between two words with small supports the value of such a
chain grows at most like `Xᵏ`, where `X` depends only on the one field (`slabs_le`).
-/

open Filter Topology GoT LatticeGap Function LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes

noncomputable section
namespace Board

/-! ### Gaps in time -/

/-- The supports follow each other in time with gaps `δ`. -/
def Gap (δ : ℝ) (w : Wd) : Prop := w.Pairwise fun p q => ∀ x ∈ tsupport p.2, ∀ y ∈ tsupport q.2, x 0 + δ ≤ y 0

theorem Gap.mono {δ δ' : ℝ} (h : δ' ≤ δ) {w : Wd} (hw : Gap δ w) : Gap δ' w :=
  hw.imp fun hpq x hx y hy => by linarith [hpq x hx y hy]

theorem Gap.sep {δ : ℝ} {w : Wd} (hw : Gap δ w) : w.Pairwise (BoundsSplit.Sep δ) := hw.imp fun hpq x hx y hy => by
  have h1 := hpq x hx y hy
  have h2 : |(x - y) 0| ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0
  rw [PiLp.sub_apply, abs_sub_comm] at h2
  linarith [le_abs_self (y 0 - x 0)]

theorem Gap.shift {δ : ℝ} {w : Wd} (hw : Gap δ w) (v : E4) : Gap δ (w.map (shiftM v)) := by
  unfold Gap
  rw [List.pairwise_map]
  refine hw.imp fun hpq x hx y hy => ?_
  have := hpq _ (shiftT_supp hx) _ (shiftT_supp hy)
  rw [PiLp.sub_apply, PiLp.sub_apply] at this
  linarith

theorem Gap.ordered {δ : ℝ} (hδ : 0 < δ) {w : Wd} (hw : Gap δ w) (hc : ∀ p ∈ w, HasCompactSupport p.2) : Ordered w :=
  ⟨hc, hw.imp fun hpq x hx y hy => by linarith [hpq x hx y hy]⟩

theorem pair_gap {X Y : Set E4} (hX : IsCompact X) (hY : IsCompact Y) (h : ∀ x ∈ X, ∀ y ∈ Y, x 0 < y 0) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ X, ∀ y ∈ Y, x 0 + δ ≤ y 0 := by
  rcases X.eq_empty_or_nonempty with rfl | nX
  · exact ⟨1, one_pos, by simp⟩
  rcases Y.eq_empty_or_nonempty with rfl | nY
  · exact ⟨1, one_pos, by simp⟩
  have c : Continuous fun x : E4 => x 0 := by fun_prop
  obtain ⟨x, hx, mx⟩ := hX.exists_isMaxOn nX c.continuousOn
  obtain ⟨y, hy, my⟩ := hY.exists_isMinOn nY c.continuousOn
  refine ⟨y 0 - x 0, sub_pos.2 (h x hx y hy), fun x' hx' y' hy' => ?_⟩
  have h1 : x' 0 ≤ x 0 := mx hx'
  have h2 : y 0 ≤ y' 0 := my hy'
  linarith

theorem exists_gap : ∀ {w : Wd}, Ordered w → ∃ δ : ℝ, 0 < δ ∧ Gap δ w := by
  intro w
  induction w with
  | nil => exact fun _ => ⟨1, one_pos, List.Pairwise.nil⟩
  | cons p w ih =>
    intro h
    have h2 := List.pairwise_cons.1 h.2
    obtain ⟨δ, h0, h1⟩ := ih ⟨fun q hq => h.1 q (List.mem_cons_of_mem _ hq), h2.2⟩
    have hp := h.1 p List.mem_cons_self
    have key : ∀ v : Wd, (∀ q ∈ v, HasCompactSupport q.2) → (∀ q ∈ v, ∀ x ∈ tsupport p.2, ∀ y ∈ tsupport q.2, x 0 < y 0) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ v, ∀ x ∈ tsupport p.2, ∀ y ∈ tsupport q.2, x 0 + δ ≤ y 0 := by
      intro v
      induction v with
      | nil => exact fun _ _ => ⟨1, one_pos, by simp⟩
      | cons q v ih =>
        intro c1 c2
        obtain ⟨a, a0, a1⟩ := ih (fun q hq => c1 q (List.mem_cons_of_mem _ hq)) fun q hq => c2 q (List.mem_cons_of_mem _ hq)
        obtain ⟨b, b0, b1⟩ := pair_gap hp (c1 q List.mem_cons_self) (c2 q List.mem_cons_self)
        refine ⟨min a b, lt_min a0 b0, fun r hr x hx y hy => ?_⟩
        rcases List.mem_cons.1 hr with rfl | hr
        · linarith [b1 x hx y hy, min_le_right a b]
        · linarith [a1 r hr x hx y hy, min_le_left a b]
    obtain ⟨a, a0, a1⟩ := key w (fun q hq => h.1 q (List.mem_cons_of_mem _ hq)) h2.1
    refine ⟨min a δ, lt_min a0 h0, List.pairwise_cons.2 ⟨fun q hq x hx y hy => ?_, h1.mono (min_le_right _ _)⟩⟩
    linarith [a1 q hq x hx y hy, min_le_left a δ]

/-! ### The chain -/

/-- The center of the field with number `j`. -/
def tm (e : ℝ) (j : ℕ) : ℝ := 2 * e * j + e

/-- The field with number `j`: `(W, g)` or its reflection `(W', θ g)`, at time `tm e j`. -/
def slab (e : ℝ) (W W' : Label) (g : Test) (j : ℕ) : Mark := shiftM (tm e j • e0) (if Even j then (W', reflT 0 g) else (W, g))

/-- The first `k` fields. -/
def slabs (e : ℝ) (W W' : Label) (g : Test) (k : ℕ) : Wd := (List.range k).map (slab e W W' g)

section slab
variable {e : ℝ} {W W' : Label} {g : Test}

theorem slab_supp {b : E4} {a : ℝ} (hg : ∀ x ∈ tsupport g, ∀ μ, |x μ - b μ| ≤ a) (hb : b 0 = 0) (j : ℕ) :
    ∀ x ∈ tsupport (slab e W W' g j).2, ∀ μ, |x μ - (tm e j • e0 + b) μ| ≤ a := by
  intro x hx μ
  have h1 := shiftT_supp hx
  rw [PiLp.add_apply, ← sub_sub, ← PiLp.sub_apply]
  split at h1
  · have h2 := hg _ (reflT_supp h1) μ
    rw [flip_apply] at h2
    split at h2
    · rename_i h; subst h; rw [hb] at h2 ⊢; rw [sub_zero, abs_neg] at h2; rwa [sub_zero]
    · exact h2
  · exact hg _ h1 μ

theorem tsupport_shift {f : Test} (v : E4) (h : (tsupport f).Nonempty) : (tsupport (shiftT v f)).Nonempty := by
  obtain ⟨x, hx⟩ := h
  have e : shiftT (-v) (shiftT v f) = f := SchwartzMap.ext fun x => by show f (x - -v - v) = f x; rw [sub_neg_eq_add, add_sub_cancel_right]
  rw [← e] at hx
  exact ⟨_, shiftT_supp hx⟩

theorem slab_nonempty (h : (tsupport g).Nonempty) (j : ℕ) : (tsupport (slab e W W' g j).2).Nonempty := by
  refine tsupport_shift _ ?_
  split
  · obtain ⟨x, hx⟩ := h
    rw [← reflT_reflT 0 g] at hx
    exact ⟨_, reflT_supp hx⟩
  · exact h

theorem slab_norm (j n : ℕ) : SchwartzMap.seminorm ℂ 0 n (slab e W W' g j).2 ≤ SchwartzMap.seminorm ℂ 0 n g := by
  refine (shiftT_norm _ _ n).trans ?_
  split
  · exact reflT_norm 0 g n
  · exact le_rfl

theorem slab_compact (h : HasCompactSupport g) (j : ℕ) : HasCompactSupport (slab e W W' g j).2 := by
  refine compact_shift ?_ _
  split
  · exact compact_refl h 0
  · exact h

theorem slab_label (j : ℕ) : (slab e W W' g j).1 = W ∨ (slab e W W' g j).1 = W' := by
  unfold slab; split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem slab_time {b : E4} {a : ℝ} (hg : ∀ x ∈ tsupport g, ∀ μ, |x μ - b μ| ≤ a) (hb : b 0 = 0) (j : ℕ) :
    ∀ x ∈ tsupport (slab e W W' g j).2, tm e j - a ≤ x 0 ∧ x 0 ≤ tm e j + a := by
  intro x hx
  have := abs_le.1 (slab_supp hg hb j x hx 0)
  rw [PiLp.add_apply, e0_apply, if_pos rfl, hb] at this
  constructor <;> linarith [this.1, this.2]

theorem slabs_gap (he : 0 < e) {b : E4} (hg : ∀ x ∈ tsupport g, ∀ μ, |x μ - b μ| ≤ e / 4) (hb : b 0 = 0) (k : ℕ) : Gap e (slabs e W W' g k) := by
  unfold Gap slabs
  rw [List.pairwise_map]
  refine List.pairwise_lt_range.imp fun {i j} hij x hx y hy => ?_
  have h1 := slab_time hg hb i x hx
  have h2 := slab_time hg hb j y hy
  have h3 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  unfold tm at h1 h2
  nlinarith

/-- The whole word has gaps. -/
theorem chain_gap (he : 0 < e) {b : E4} (hg : ∀ x ∈ tsupport g, ∀ μ, |x μ - b μ| ≤ e / 4) (hb : b 0 = 0) {u v : Wd} {δ : ℝ} (hδ : δ ≤ e / 4)
    (huv : Gap δ (u ++ v)) (hu : ∀ p ∈ u, ∀ x ∈ tsupport p.2, x 0 < 0) (hv : ∀ p ∈ v, ∀ x ∈ tsupport p.2, 0 < x 0) (k : ℕ) :
    Gap δ (u ++ slabs e W W' g k ++ later (2 * k * e) v) := by
  have h := List.pairwise_append.1 huv
  have s0 : ∀ p ∈ slabs e W W' g k, ∀ x ∈ tsupport p.2, 3 / 4 * e ≤ x 0 ∧ x 0 ≤ 2 * k * e - 3 / 4 * e := fun p hp x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    have h1 := slab_time hg hb j x hx
    have h2 : (j : ℝ) + 1 ≤ k := by exact_mod_cast List.mem_range.1 hj
    have h3 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    unfold tm at h1
    constructor <;> nlinarith
  refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨h.1, (slabs_gap he hg hb k).mono (by linarith), fun p hp q hq x hx y hy => ?_⟩,
    Gap.shift h.2.1 _, fun p hp q hq x hx y hy => ?_⟩
  · linarith [hu p hp x hx, (s0 q hq y hy).1]
  · obtain ⟨r, hr, z, hz, e1⟩ := later_supp hq hy
    have h0 : (0 : ℝ) ≤ 2 * k * e := by positivity
    rcases List.mem_append.1 hp with hp | hp
    · linarith [h.2.2 p hp r hr x hx z hz]
    · linarith [hv r hr z hz, (s0 p hp x hx).2]

end slab

/-! ### The bound -/

theorem exists_labels {tr : Trajectory} {D : Notes tr} (hC : Conventions D) : ∀ w : Wd, (∀ p ∈ w, p.1 ∈ D.G) →
    ∃ 𝓥 : Finset Label, (∀ p ∈ w, p.1 ∈ 𝓥) ∧ (∀ V ∈ 𝓥, V ∈ D.G) ∧ ∀ μ, ∀ V ∈ 𝓥, D.θ μ V ∈ 𝓥 := by
  classical
  intro w
  induction w with
  | nil => exact fun _ => ⟨∅, by simp, by simp, by simp⟩
  | cons p w ih =>
    intro h
    obtain ⟨𝓥, a1, a2, a3⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨𝓦, b1, b2, b3⟩ := hC.orbit p.1 (h p List.mem_cons_self)
    refine ⟨𝓥 ∪ 𝓦, fun q hq => ?_, fun V hV => (Finset.mem_union.1 hV).elim (a2 V) (b2 V), fun μ V hV => ?_⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact Finset.mem_union_right _ b1
      · exact Finset.mem_union_left _ (a1 q hq)
    · exact (Finset.mem_union.1 hV).elim (fun h => Finset.mem_union_left _ (a3 μ V h)) fun h => Finset.mem_union_right _ (b3 μ V h)

theorem exists_size (r : ℕ) : ∀ w : Wd, ∃ B : ℝ, 0 < B ∧ ∀ p ∈ w, ∀ j ≤ r, SchwartzMap.seminorm ℂ 0 j p.2 ≤ B := by
  intro w
  induction w with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons p w ih =>
    obtain ⟨B, h0, h1⟩ := ih
    have hn : ∀ j, 0 ≤ SchwartzMap.seminorm ℂ 0 j p.2 := fun j => apply_nonneg _ _
    refine ⟨B + ∑ j ∈ Finset.range (r + 1), SchwartzMap.seminorm ℂ 0 j p.2, add_pos_of_pos_of_nonneg h0 (Finset.sum_nonneg fun j _ => hn j), fun q hq j hj => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · have := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
      linarith
    · linarith [h1 q hq j hj, Finset.sum_nonneg (s := Finset.range (r + 1)) fun j _ => hn j]

/-- The time axis: the fields of the chain keep the distance `e/2` from the planes. -/
theorem far_time {M : ℕ} {e y : ℝ} (he : 0 < e) (hy : |y| ≤ e / 4) (j : ℕ) (a : ℤ) : e / 4 + e / 4 ≤ |tm e j - y - 2 * M * e * a| := by
  have hy := abs_le.1 hy
  unfold tm
  rcases lt_or_le ((j : ℤ) - M * a) 0 with h | h
  · have h' : (j : ℝ) - M * a + 1 ≤ 0 := by exact_mod_cast h
    rw [abs_of_nonpos] <;> nlinarith
  · have h' : (0 : ℝ) ≤ j - M * a := by exact_mod_cast h
    rw [abs_of_nonneg] <;> nlinarith

/-- The cell of the field with number `j` in time is `j / M`. -/
theorem time_cell {M : ℕ} (hM : 0 < M) {e y ℓ : ℝ} (hℓ : ℓ = 2 * M * e) (he : 0 < e) (hy : |y| ≤ e / 4) (i : ℕ) {x : ℝ}
    (hx : tm e i - e / 4 ≤ x + y ∧ x + y ≤ tm e i + e / 4) : ⌊x / ℓ⌋ = ((i / M : ℕ) : ℤ) := by
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have ℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  rw [Int.floor_eq_iff, le_div_iff₀ ℓ0, div_lt_iff₀ ℓ0]
  unfold tm at hx
  have h2 : ((M * (i / M) : ℕ) : ℝ) ≤ i := by exact_mod_cast Nat.mul_div_le i M
  have h3 : (i : ℝ) + 1 ≤ ((M * (i / M) + M : ℕ) : ℝ) := by exact_mod_cast Nat.lt_mul_div_succ i hM
  rw [Int.cast_natCast]
  rw [Nat.cast_mul] at h2
  rw [Nat.cast_add, Nat.cast_mul] at h3
  have h4 := abs_le.1 hy
  have h5 := mul_le_mul_of_nonneg_left h2 he.le
  have h6 := mul_le_mul_of_nonneg_left h3 he.le
  rw [hℓ]
  constructor <;> linarith [hx.1, hx.2, h4.1, h4.2]

/-- The other axes. -/
theorem far_space {ℓ e y b : ℝ} (hℓ : 2 * e ≤ ℓ) (he : 0 < e) (hy : |y - (b + ℓ / 2)| ≤ e / 4) (a : ℤ) : e / 4 + e / 4 ≤ |b - y - ℓ * a| := by
  have hy := abs_le.1 hy
  rcases lt_or_le a 0 with h | h
  · have h' : (a : ℝ) + 1 ≤ 0 := by exact_mod_cast h
    rw [abs_of_nonneg] <;> nlinarith
  · have h' : (0 : ℝ) ≤ a := by exact_mod_cast h
    rw [abs_of_nonpos] <;> nlinarith

end Board
