import TargetReconstruction.Periodic.ChainRefine

/-! # The positions and sizes of the links -/

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section

namespace Chain
variable {V : Type}

theorem size_pos {g : Test} (hg : g ≠ 0) (r : ℕ) : 0 < size r g := by
  by_contra! h
  apply hg
  ext x
  have h0 : SchwartzMap.seminorm ℂ 0 0 g ≤ size r g :=
    Seminorm.le_finset_sup_apply (Finset.mem_range.mpr (Nat.succ_pos r))
  have h1 := (SchwartzMap.le_seminorm ℂ 0 0 g x).trans (h0.trans h)
  simpa using h1

theorem supp_nonempty {g : Test} (hg : g ≠ 0) : (tsupport g).Nonempty := by
  by_contra h
  apply hg
  ext x
  exact image_eq_zero_of_notMem_tsupport (fun hx => h ⟨x,hx⟩)

theorem shift_ne {g : Test} (hg : g ≠ 0) (a : Space) : shift a g ≠ 0 := by
  intro h
  apply hg
  ext x
  have := congrArg (fun f : Test => f (x + a)) h
  simp only [shift_apply, add_sub_cancel_right] at this
  exact this

variable [AddCommGroup V] [Module ℂ V] {o : Ops V} {e : ℝ} {v : V} {g : Test} {b : Space}

/-- The displacement of the link numbered j. -/
def tm (e : ℝ) (j : ℕ) : ℝ := -((2 * j + 1) * e)

theorem link_eq (o : Ops V) (e : ℝ) (v : V) (g : Test) (j : ℕ) :
    link o e v g j = move (tm e j • e₃) (if Even j then (o.star v, mirrorT 3 g) else (v,g)) := by
  unfold link
  split <;> rfl

theorem link_support (hg : ∀ x ∈ tsupport g, ∀ μ, |x μ - b μ| ≤ e / 4) (hb : b 3 = 0) (j : ℕ) :
    ∀ x ∈ tsupport (link o e v g j).2, ∀ μ, |x μ - (tm e j • e₃ + b) μ| ≤ e / 4 := by
  rw [link_eq]
  intro x hx μ
  have h1 := shift_supp hx
  rw [PiLp.add_apply, ← sub_sub, ← PiLp.sub_apply]
  split at h1
  · have h2 := hg _ (mirrorT_supp h1) μ
    rw [mirror_apply] at h2
    split at h2
    · rename_i h; subst h; rw [hb] at h2 ⊢; rw [sub_zero, abs_neg] at h2; rwa [sub_zero]
    · exact h2
  · exact hg _ h1 μ

theorem link_ne (hg : g ≠ 0) (j : ℕ) : (link o e v g j).2 ≠ 0 := by
  rw [link_eq]
  apply shift_ne
  split
  · intro h
    apply hg
    rw [← mirrorT_twice 3 g]
    change mirrorT 3 g = 0 at h
    rw [h]
    ext x
    simp [mirrorT_apply]
  · exact hg

theorem link_size (j r : ℕ) : size r (link o e v g j).2 ≤ size r g := by
  rw [link_eq]
  refine (size_shift _ _ r).trans ?_
  split
  · exact size_le (mirrorT_norm _ _)
  · exact le_rfl

theorem link_compact (hc : HasCompactSupport g) (j : ℕ) : HasCompactSupport (link o e v g j).2 := by
  rw [link_eq]
  apply compact_shift
  split
  · exact compact_refl hc _
  · exact hc

theorem link_time (hg : ∀ x ∈ tsupport g, ∀ μ, |x μ - b μ| ≤ e / 4) (hb : b 3 = 0) (j : ℕ) :
    ∀ x ∈ tsupport (link o e v g j).2, tm e j - e / 4 ≤ x 3 ∧ x 3 ≤ tm e j + e / 4 := by
  intro x hx
  have := abs_le.mp (link_support hg hb j x hx 3)
  rw [PiLp.add_apply, axis, if_pos rfl, hb] at this
  constructor <;> linarith [this.1, this.2]

theorem links_gap (he : 0 < e) (hg : ∀ x ∈ tsupport g, ∀ μ, |x μ - b μ| ≤ e / 4)
    (hb : b 3 = 0) (k : ℕ) : Gap e (chain o e v g k) := by
  unfold Gap chain
  rw [List.pairwise_map]
  refine List.pairwise_lt_range.imp fun {i j} hij x hx y hy => ?_
  have h1 := link_time hg hb i x hx
  have h2 := link_time hg hb j y hy
  have h3 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  unfold tm at h1 h2
  nlinarith

/-- Uniform gaps in the whole word, including the two ends. -/
theorem chain_gap (he : 0 < e) (hg : ∀ x ∈ tsupport g, ∀ μ, |x μ - b μ| ≤ e / 4)
    (hb : b 3 = 0) {u w : Word V} {δ : ℝ} (hδ : δ ≤ e / 4)
    (huw : Gap δ (u ++ w)) (hu : Above u) (hw : Below w) (k : ℕ) :
    Gap δ (u ++ chain o e v g k ++ back (2 * k * e) w) := by
  have h := List.pairwise_append.mp huw
  have s0 : ∀ p ∈ chain o e v g k, ∀ x ∈ tsupport p.2,
      -(2 * k * e) + 3 / 4 * e ≤ x 3 ∧ x 3 ≤ -(3 / 4 * e) := fun p hp x hx => by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have h1 := link_time hg hb j x hx
    have h2 : (j : ℝ) + 1 ≤ k := by exact_mod_cast List.mem_range.mp hj
    have h3 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    unfold tm at h1
    constructor <;> nlinarith
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨h.1,
    (links_gap he hg hb k).mono (by linarith), fun p hp q hq x hx y hy => ?_⟩,
    Gap.shift h.2.1 _, fun p hp q hq x hx y hy => ?_⟩
  · linarith [hu p hp x hx, (s0 q hq y hy).2]
  · obtain ⟨r, hr, z, hz, e1⟩ := back_supp hq hy
    have h0 : (0 : ℝ) ≤ 2 * k * e := by positivity
    rcases List.mem_append.mp hp with hp | hp
    · linarith [h.2.2 p hp r hr x hx z hz]
    · linarith [hw r hr z hz, (s0 p hp x hx).1]

theorem chain_dec (he : 0 < e) (hg : ∀ x ∈ tsupport g, ∀ μ, |x μ - b μ| ≤ e / 4)
    (hb : b 3 = 0) (hc : HasCompactSupport g) {u w : Word V}
    (huw : Decreasing (u ++ w)) (hu : Above u) (hw : Below w) (k : ℕ) :
    Decreasing (u ++ chain o e v g k ++ back (2 * k * e) w) := by
  obtain ⟨δ,h0,h1⟩ := exists_gap huw
  refine (chain_gap he hg hb (min_le_left _ _) (h1.mono (min_le_right (e / 4) δ)) hu hw k).ordered
    (lt_min (by linarith) h0) fun p hp => ?_
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · exact huw.1 p (List.mem_append_left _ hp)
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp; exact link_compact hc j
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp; exact compact_shift (huw.1 r (List.mem_append_right _ hr)) _

/-- Put the spatial center near the center of cell zero. -/
def base (ℓ e : ℝ) (b : Space) : Space :=
  WithLp.toLp 2 fun μ => if μ = 3 then -(e / 4) else b μ - ℓ / 2 - e / 4

def index (m j : ℕ) (μ : Fin 4) : ℤ := if μ = 3 then -((j / m : ℕ) : ℤ) - 1 else 0

/-- Each block of m consecutive links lies in a single time cell. -/
theorem link_cell {ℓ : ℝ} {m : ℕ} (hm : 0 < m) (hℓ : ℓ = 2 * m * e) (he : 0 < e)
    (hg : ∀ x ∈ tsupport g, ∀ μ, |x μ - b μ| ≤ e / 4) (hb : b 3 = 0)
    {y : Space} (hy : ∀ μ, base ℓ e b μ ≤ y μ ∧ y μ ≤ base ℓ e b μ + e / 2) (j : ℕ) :
    tsupport (move (-y) (link o e v g j)).2 ⊆ Cell ℓ (e / 4) (index m j) := by
  intro x hx μ
  have h := abs_le.mp (link_support hg hb j _ (shift_supp hx) μ)
  rw [PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, axis] at h
  have h' := hy μ
  change (if μ = 3 then -(e / 4) else b μ - ℓ / 2 - e / 4) ≤ y μ ∧
    y μ ≤ (if μ = 3 then -(e / 4) else b μ - ℓ / 2 - e / 4) + e / 2 at h'
  by_cases hμ : μ = 3
  · subst μ
    simp only [if_true, hb, index, tm, Int.cast_sub, Int.cast_neg, Int.cast_natCast,
      Int.cast_one] at h h' ⊢
    have h2 : ((m * (j / m) : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.mul_div_le j m
    have h3 : (j : ℝ) + 1 ≤ ((m * (j / m) + m : ℕ) : ℝ) := by exact_mod_cast Nat.lt_mul_div_succ j hm
    rw [Nat.cast_mul] at h2
    rw [Nat.cast_add, Nat.cast_mul] at h3
    have h5 := mul_le_mul_of_nonneg_left h2 he.le
    have h6 := mul_le_mul_of_nonneg_left h3 he.le
    rw [hℓ]
    constructor <;> linarith [h.1,h.2,h'.1,h'.2]
  · simp only [if_neg hμ, index, Int.cast_zero] at h h' ⊢
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h2 : 2 * e ≤ ℓ := by rw [hℓ]; nlinarith
    constructor <;> linarith [h.1,h.2,h'.1,h'.2]

end Chain
end
end TargetReconstruction.Periodic

