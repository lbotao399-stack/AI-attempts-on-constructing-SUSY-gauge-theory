import SchwartzKernel.Proportional
import SchwartzKernel.Avoid
import SchwartzKernel.Pieces

/-! # A functional of two functions that vanishes on derivatives is a constant times the two integrals

`Q` is open and convex, `Z` is closed and countable, the dimension is at least two. The functional is defined for functions with compact
support in `Q` whose differences avoid `Z`. Near each pair of points it is `c ∫ f ∫ g` (`Flat.near`), `c` is locally constant, and the set of
pairs is connected (`Flat.joined`). A partition of unity gives the general case (`Flat.constant`). -/

noncomputable section

open scoped ContDiff SchwartzMap Topology
open MeasureTheory Filter Metric Set

namespace SchwartzKernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Two sets in `Q` whose differences avoid `Z`. -/
def Apart (Q Z K L : Set V) : Prop := K ⊆ Q ∧ L ⊆ Q ∧ ∀ x ∈ K, ∀ y ∈ L, x - y ∉ Z

omit [InnerProductSpace ℝ V] in
theorem Apart.mono {Q Z K L K' L' : Set V} (h : Apart Q Z K L) (k : K' ⊆ K) (l : L' ⊆ L) : Apart Q Z K' L' :=
  ⟨k.trans h.1, l.trans h.2.1, fun x hx y hy => h.2.2 x (k hx) y (l hy)⟩

/-- The set of pairs. -/
def pairs (Q Z : Set V) : Set (V × V) := {z | z.1 ∈ Q ∧ z.2 ∈ Q ∧ z.1 - z.2 ∉ Z}

omit [InnerProductSpace ℝ V] in
theorem isOpen_pairs {Q Z : Set V} (hQ : IsOpen Q) (hZ : IsClosed Z) : IsOpen (pairs Q Z) :=
  (hQ.preimage continuous_fst).inter ((hQ.preimage continuous_snd).inter
    (hZ.isOpen_compl.preimage (continuous_fst.sub continuous_snd)))

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Linear and locally bounded in each variable, zero on derivatives. -/
structure Flat (Q Z : Set V) (B : 𝓢(V, ℂ) → 𝓢(V, ℂ) → ℂ) : Prop where
  loc₁ : ∀ K (g : 𝓢(V, ℂ)), IsCompact K → HasCompactSupport g → Apart Q Z K (tsupport g) → Loc K fun f => B f g
  loc₂ : ∀ L (f : 𝓢(V, ℂ)), IsCompact L → HasCompactSupport f → Apart Q Z (tsupport f) L → Loc L (B f)
  d₁ : ∀ v (f g : 𝓢(V, ℂ)), HasCompactSupport f → HasCompactSupport g → Apart Q Z (tsupport f) (tsupport g) →
    B (SchwartzMap.pderivCLM ℂ v f) g = 0
  d₂ : ∀ v (f g : 𝓢(V, ℂ)), HasCompactSupport f → HasCompactSupport g → Apart Q Z (tsupport f) (tsupport g) →
    B f (SchwartzMap.pderivCLM ℂ v g) = 0

/-- `B` is `c ∫ f ∫ g` near the pair `z`, up to distance `r`. -/
def Good (B : 𝓢(V, ℂ) → 𝓢(V, ℂ) → ℂ) (z : V × V) (r : ℝ) (c : ℂ) : Prop :=
  ∀ f g : 𝓢(V, ℂ), tsupport f ⊆ closedBall z.1 r → tsupport g ⊆ closedBall z.2 r → B f g = c * (∫ x, f x) * ∫ x, g x

variable {Q Z : Set V} {B : 𝓢(V, ℂ) → 𝓢(V, ℂ) → ℂ}

theorem Flat.near (h : Flat Q Z B) {p q : V} {r : ℝ} (hr : 0 < r) (ok : Apart Q Z (closedBall p (r + r)) (closedBall q (r + r))) :
    ∃ c, Good B (p, q) r c := by
  obtain ⟨a, ha, ia⟩ := exists_bump p hr
  obtain ⟨b, hb, ib⟩ := exists_bump q hr
  have big (x : V) : closedBall x r ⊆ closedBall x (r + r) := closedBall_subset_closedBall (by linarith)
  refine ⟨B a b, fun f g hf hg => ?_⟩
  have cg := compact_of_ball hg
  have ca := compact_of_ball ha
  have okg := ok.mono subset_rfl (hg.trans (big q))
  have oka := ok.mono (ha.trans (big p)) subset_rfl
  have e₁ : B f g * ∫ x, a x = B a g * ∫ x, f x :=
    (h.loc₁ _ g (isCompact_closedBall _ _) cg okg).proportional
      (fun v u hu => h.d₁ v u g (compact_of_ball hu) cg (okg.mono hu subset_rfl)) hf ha
  have e₂ : B a g * ∫ x, b x = B a b * ∫ x, g x :=
    (h.loc₂ _ a (isCompact_closedBall _ _) ca oka).proportional
      (fun v u hu => h.d₂ v a u ca (compact_of_ball hu) (oka.mono subset_rfl hu)) hg hb
  rw [ia, mul_one] at e₁
  rw [ib, mul_one] at e₂
  rw [e₁, e₂]; ring

theorem Good.mono {z w : V × V} {r s : ℝ} {c : ℂ} (h : Good B z r c) (hw : dist w z + s ≤ r) : Good B w s c := by
  have h1 : dist w.1 z.1 ≤ dist w z := le_max_left _ _
  have h2 : dist w.2 z.2 ≤ dist w z := le_max_right _ _
  exact fun f g hf hg => h f g (hf.trans (closedBall_subset_closedBall' (by linarith)))
    (hg.trans (closedBall_subset_closedBall' (by linarith)))

theorem Good.unique {z : V × V} {r r' : ℝ} {c c' : ℂ} (hr : 0 < r) (hr' : 0 < r') (h : Good B z r c) (h' : Good B z r' c') : c = c' := by
  obtain ⟨a, ha, ia⟩ := exists_bump z.1 (lt_min hr hr')
  obtain ⟨b, hb, ib⟩ := exists_bump z.2 (lt_min hr hr')
  have l (x : V) : closedBall x (min r r') ⊆ closedBall x r := closedBall_subset_closedBall (min_le_left _ _)
  have l' (x : V) : closedBall x (min r r') ⊆ closedBall x r' := closedBall_subset_closedBall (min_le_right _ _)
  have e := h a b (ha.trans (l _)) (hb.trans (l _))
  have e' := h' a b (ha.trans (l' _)) (hb.trans (l' _))
  rw [ia, ib, mul_one, mul_one] at e e'
  rw [← e, e']

/-- The same constant at two pairs. -/
def Same (B : 𝓢(V, ℂ) → 𝓢(V, ℂ) → ℂ) (z w : V × V) : Prop := ∃ c r s, 0 < r ∧ 0 < s ∧ Good B z r c ∧ Good B w s c

theorem Same.symm {z w : V × V} : Same B z w → Same B w z := fun ⟨c, r, s, hr, hs, a, b⟩ => ⟨c, s, r, hs, hr, b, a⟩

theorem Same.trans {z w u : V × V} : Same B z w → Same B w u → Same B z u := by
  rintro ⟨c, r, s, hr, hs, a, b⟩ ⟨c', r', s', hr', hs', a', b'⟩
  obtain rfl := b.unique hs hr' a'
  exact ⟨c, r, s', hr, hs', a, b'⟩

theorem Flat.exists_good (h : Flat Q Z B) (hQ : IsOpen Q) (hZ : IsClosed Z) {z : V × V} (hz : z ∈ pairs Q Z) :
    ∃ c r, 0 < r ∧ Good B z r c := by
  obtain ⟨ε, hε, sub⟩ := isOpen_iff.1 (isOpen_pairs hQ hZ) z hz
  have mem {x y : V} (hx : x ∈ closedBall z.1 (ε / 4 + ε / 4)) (hy : y ∈ closedBall z.2 (ε / 4 + ε / 4)) : (x, y) ∈ pairs Q Z :=
    sub (mem_ball.2 (max_lt (lt_of_le_of_lt hx (by linarith)) (lt_of_le_of_lt hy (by linarith))))
  have c0 (x : V) : x ∈ closedBall x (ε / 4 + ε / 4) := mem_closedBall_self (by linarith)
  obtain ⟨c, hc⟩ := h.near (p := z.1) (q := z.2) (r := ε / 4) (by linarith)
    ⟨fun x hx => (mem hx (c0 _)).1, fun y hy => (mem (c0 _) hy).2.1, fun x hx y hy => (mem hx hy).2.2⟩
  exact ⟨c, ε / 4, by linarith, hc⟩

/-- The constant is the same on a connected set of pairs. -/
theorem Flat.same_of_preconnected (h : Flat Q Z B) (hQ : IsOpen Q) (hZ : IsClosed Z) {S : Set (V × V)} (hS : IsPreconnected S)
    (sub : S ⊆ pairs Q Z) {z w : V × V} (hz : z ∈ S) (hw : w ∈ S) : Same B z w := by
  refine hS.induction₂ (Same B) (fun x hx => ?_) (fun _ _ _ _ _ _ => Same.trans) (fun _ _ _ _ => Same.symm) hz hw
  obtain ⟨c, r, hr, g⟩ := h.exists_good hQ hZ (sub hx)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hr))] with y hy
  exact ⟨c, r, r / 2, hr, half_pos hr, g, g.mono (by have := mem_ball.1 hy; linarith)⟩

theorem Flat.move₁ (h : Flat Q Z B) (hQ : IsOpen Q) (cQ : Convex ℝ Q) (hZ : IsClosed Z) (cZ : Z.Countable) (dim : 1 < Module.rank ℝ V)
    {a b q : V} (ha : (a, q) ∈ pairs Q Z) (hb : (b, q) ∈ pairs Q Z) : Same B (a, q) (b, q) := by
  have cs : ({x | x - q ∈ Z} : Set V).Countable := cZ.preimage (sub_left_injective (b := q))
  obtain ⟨m, _, s₁, s₂⟩ := exists_corner dim hQ cQ cs ha.1 hb.1 ha.2.2 hb.2.2
  have go {x : V} (s : segment ℝ x m ⊆ Q \ {x | x - q ∈ Z}) : Same B (x, q) (m, q) := by
    refine h.same_of_preconnected hQ hZ (S := (fun y => (y, q)) '' segment ℝ x m)
      ((convex_segment x m).isPreconnected.image _ (by fun_prop)) ?_ (mem_image_of_mem _ (left_mem_segment ℝ x m))
      (mem_image_of_mem _ (right_mem_segment ℝ x m))
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(s hy).1, ha.2.1, (s hy).2⟩
  exact (go s₁).trans (go s₂).symm

theorem Flat.move₂ (h : Flat Q Z B) (hQ : IsOpen Q) (cQ : Convex ℝ Q) (hZ : IsClosed Z) (cZ : Z.Countable) (dim : 1 < Module.rank ℝ V)
    {p a b : V} (ha : (p, a) ∈ pairs Q Z) (hb : (p, b) ∈ pairs Q Z) : Same B (p, a) (p, b) := by
  have cs : ({x | p - x ∈ Z} : Set V).Countable := cZ.preimage (sub_right_injective (b := p))
  obtain ⟨m, _, s₁, s₂⟩ := exists_corner dim hQ cQ cs ha.2.1 hb.2.1 ha.2.2 hb.2.2
  have go {x : V} (s : segment ℝ x m ⊆ Q \ {x | p - x ∈ Z}) : Same B (p, x) (p, m) := by
    refine h.same_of_preconnected hQ hZ (S := (fun y => (p, y)) '' segment ℝ x m)
      ((convex_segment x m).isPreconnected.image _ (by fun_prop)) ?_ (mem_image_of_mem _ (left_mem_segment ℝ x m))
      (mem_image_of_mem _ (right_mem_segment ℝ x m))
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨ha.1, (s hy).1, (s hy).2⟩
  exact (go s₁).trans (go s₂).symm

/-- The constant is the same at any two pairs. -/
theorem Flat.joined (h : Flat Q Z B) (hQ : IsOpen Q) (cQ : Convex ℝ Q) (hZ : IsClosed Z) (cZ : Z.Countable) (dim : 1 < Module.rank ℝ V)
    {z w : V × V} (hz : z ∈ pairs Q Z) (hw : w ∈ pairs Q Z) : Same B z w := by
  obtain ⟨p, q⟩ := z
  obtain ⟨p', q'⟩ := w
  have cs (q : V) : ({x | x - q ∈ Z} : Set V).Countable := cZ.preimage (sub_left_injective (b := q))
  haveI : Nontrivial V := rank_pos_iff_nontrivial.1 (zero_lt_one.trans dim)
  obtain ⟨m, mQ, hm⟩ := (((cs q).union (cs q')).dense_compl ℝ).inter_open_nonempty Q hQ ⟨p, hz.1⟩
  simp only [compl_union, mem_inter_iff, mem_compl_iff, mem_setOf_eq] at hm
  have m₁ : (m, q) ∈ pairs Q Z := ⟨mQ, hz.2.1, hm.1⟩
  have m₂ : (m, q') ∈ pairs Q Z := ⟨mQ, hw.2.1, hm.2⟩
  exact ((h.move₁ hQ cQ hZ cZ dim hz m₁).trans (h.move₂ hQ cQ hZ cZ dim m₁ m₂)).trans (h.move₁ hQ cQ hZ cZ dim m₂ hw)

/-- One radius works on a product of compact sets. -/
theorem uniform {K L : Set V} (hK : IsCompact K) (hL : IsCompact L) {c : ℂ} (h : ∀ z ∈ K ×ˢ L, ∃ r, 0 < r ∧ Good B z r c) :
    ∃ r, 0 < r ∧ ∀ z ∈ K ×ˢ L, Good B z r c := by
  choose! r hr hg using h
  obtain ⟨δ, hδ, hc⟩ := lebesgue_number_lemma_of_metric (hK.prod hL) (c := fun i : ↥(K ×ˢ L) => ball (i : V × V) (r i))
    (fun _ => isOpen_ball) fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hr z hz)⟩
  refine ⟨δ / 2, half_pos hδ, fun z hz f g hf hg' => ?_⟩
  obtain ⟨⟨w, hw⟩, sub⟩ := hc z hz
  have mem {x y : V} (hx : x ∈ closedBall z.1 (δ / 2)) (hy : y ∈ closedBall z.2 (δ / 2)) : (x, y) ∈ ball w (r w) :=
    sub (mem_ball.2 (max_lt (lt_of_le_of_lt hx (half_lt_self hδ)) (lt_of_le_of_lt hy (half_lt_self hδ))))
  have c0 (x : V) : x ∈ closedBall x (δ / 2) := mem_closedBall_self (half_pos hδ).le
  exact hg w hw f g (hf.trans fun x hx => (le_max_left _ _).trans (mem_ball.1 (mem hx (c0 _))).le)
    (hg'.trans fun y hy => (le_max_right _ _).trans (mem_ball.1 (mem (c0 _) hy)).le)

theorem int_lin (c : ℂ) (f f' : 𝓢(V, ℂ)) : ∫ x, (c • f + f') x = c * (∫ x, f x) + ∫ x, f' x := by
  have i := f.integrable (μ := volume)
  have i' := f'.integrable (μ := volume)
  rw [← integral_const_mul, ← integral_add (i.const_mul c) i']; rfl

/-- **The functional is a constant times the two integrals.** -/
theorem Flat.constant (h : Flat Q Z B) (hQ : IsOpen Q) (cQ : Convex ℝ Q) (hZ : IsClosed Z) (cZ : Z.Countable)
    (dim : 1 < Module.rank ℝ V) : ∃ c : ℂ, ∀ f g : 𝓢(V, ℂ), HasCompactSupport f → HasCompactSupport g →
      Apart Q Z (tsupport f) (tsupport g) → B f g = c * (∫ x, f x) * ∫ x, g x := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ z ∈ pairs Q Z, ∃ r, 0 < r ∧ Good B z r c := by
    rcases (pairs Q Z).eq_empty_or_nonempty with e | ⟨z, hz⟩
    · exact ⟨0, fun z hz => by rw [e] at hz; exact hz.elim⟩
    · obtain ⟨c, r, hr, g⟩ := h.exists_good hQ hZ hz
      refine ⟨c, fun w hw => ?_⟩
      obtain ⟨c', r', s, hr', hs, a, b⟩ := h.joined hQ cQ hZ cZ dim hz hw
      obtain rfl := g.unique hr hr' a
      exact ⟨s, hs, b⟩
  refine ⟨c, fun f g cf cg ok => ?_⟩
  obtain ⟨r, hr, good⟩ := uniform cf.isCompact cg.isCompact fun z hz => hc z ⟨ok.1 hz.1, ok.2.1 hz.2, ok.2.2 _ hz.1 _ hz.2⟩
  refine sub_eq_zero.1 (zero_of_small (ℓ := fun f => B f g - c * (∫ x, f x) * ∫ x, g x) cf.isCompact hr (fun a u u' hu hu' => ?_)
    (fun x hx u hu bu => ?_) f subset_rfl)
  · beta_reduce
    rw [(h.loc₁ _ g cf.isCompact cg ok).lin a u u' hu hu', int_lin]; ring
  · have cu := compact_of_ball bu
    have oku := ok.mono hu subset_rfl
    refine zero_of_small (ℓ := fun g => B u g - c * (∫ x, u x) * ∫ x, g x) cg.isCompact hr (fun a w w' hw hw' => ?_)
      (fun y hy w hw bw => ?_) g subset_rfl
    · beta_reduce
      rw [(h.loc₂ _ u cg.isCompact cu oku).lin a w w' hw hw', int_lin]; ring
    · exact sub_eq_zero.2 (good (x, y) ⟨hx, hy⟩ u w bu bw)

end SchwartzKernel
