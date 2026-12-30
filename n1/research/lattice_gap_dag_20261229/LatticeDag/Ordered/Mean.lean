import LatticeDag.Chessboard
import LatticeDag.Scalar
import LatticeDag.Xi
import Map.VacuumNonzero
import LatticeDag.Ordered.Bridge

/-!
# The bridge for words with their own mean values (large torus A)

`ContactIsLower R z R' z'` compares words with the scalars `z`, `z'` subtracted. `corrA`, `R.corr` and `corr0` subtract the exact mean value of each
field. The bridge for them is a theorem (`near_mean`): expand each factor `field - mean = (field - z) - ⟨field - z⟩`. It needs that each fixed word
is bounded in the cutoff at a fixed period; this is `ManyFields` at mass 0 and `MassComparison` at the residual mass.
-/

open Filter Topology GoT Function MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01 LatticeDag.BoundsSplit LatticeDag.Compact
noncomputable section
namespace LatticeDag.Ordered

/-! ## Two sequences with difference 0 in the limit, one of them bounded -/

def Bounded (a : ℕ → ℂ) : Prop := ∃ K : ℝ, ∀ᶠ N in atTop, ‖a N‖ ≤ K

def Close (a b : ℕ → ℂ) : Prop := Tendsto (fun N => a N - b N) atTop (𝓝 0) ∧ Bounded a

theorem Bounded.mul_zero {a b : ℕ → ℂ} (h : Bounded a) (hb : Tendsto b atTop (𝓝 0)) : Tendsto (fun N => a N * b N) atTop (𝓝 0) := by
  obtain ⟨K, h⟩ := h
  have : Tendsto (fun N => |K| * ‖b N‖) atTop (𝓝 0) := by simpa using hb.norm.const_mul |K|
  refine squeeze_zero_norm' (h.mono fun N hN => ?_) this
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hN.trans (le_abs_self K)) (norm_nonneg _)

theorem Close.sub {a b a' b' : ℕ → ℂ} (h : Close a b) (h' : Close a' b') : Close (fun N => a N - a' N) fun N => b N - b' N := by
  obtain ⟨h1, K, h2⟩ := h
  obtain ⟨h1', K', h2'⟩ := h'
  refine ⟨by simpa using (h1.sub h1').congr fun N => by ring, K + K', ?_⟩
  filter_upwards [h2, h2'] with N x y
  exact (norm_sub_le _ _).trans (add_le_add x y)

theorem Close.mul {a b a' b' : ℕ → ℂ} (h : Close a b) (h' : Close a' b') : Close (fun N => a N * a' N) fun N => b N * b' N := by
  refine ⟨?_, ?_⟩
  · have := ((h.2.mul_zero h'.1).add (h'.2.mul_zero h.1)).sub (h.1.mul h'.1)
    simp only [add_zero, mul_zero, sub_zero] at this
    exact this.congr fun N => by ring
  · obtain ⟨-, K, h2⟩ := h
    obtain ⟨-, K', h2'⟩ := h'
    refine ⟨|K| * K', ?_⟩
    filter_upwards [h2, h2'] with N x y
    rw [norm_mul]
    exact mul_le_mul (x.trans (le_abs_self K)) y (norm_nonneg _) (abs_nonneg K)

/-- The expansion of a product of fields around their mean values, for two sequences of words. -/
theorem center_close {n : ℕ → ℕ} [∀ N, NeZero (n N)] {β m : ℕ → ℝ} {A B : ∀ N, Mark → Config (n N) → Obs (n N)}
    (hA : ∀ N p, A N p ∈ Good (n N)) (hB : ∀ N p, B N p ∈ Good (n N)) (e e' : ℕ → Mark → ℂ) : ∀ l u : Word,
    (∀ s, s.Sublist l → Close (fun N => expect (β N) (m N) ((u ++ s).map (A N)).prod) fun N => expect (β N) (m N) ((u ++ s).map (B N)).prod) →
    (∀ p ∈ l, Close (fun N => e N p) fun N => e' N p) →
    Close (fun N => expect (β N) (m N) ((u.map (A N)).prod * (l.map fun p => A N p - e N p • (1 : Config (n N) → Obs (n N))).prod))
      fun N => expect (β N) (m N) ((u.map (B N)).prod * (l.map fun p => B N p - e' N p • (1 : Config (n N) → Obs (n N))).prod) := by
  have step : ∀ {A : ∀ N, Mark → Config (n N) → Obs (n N)} (_ : ∀ N p, A N p ∈ Good (n N)) (e : ℕ → Mark → ℂ) (u t : Word) (p : Mark) (N : ℕ),
      expect (β N) (m N) ((u.map (A N)).prod * ((p :: t).map fun p => A N p - e N p • (1 : Config (n N) → Obs (n N))).prod) =
      expect (β N) (m N) (((u ++ [p]).map (A N)).prod * (t.map fun p => A N p - e N p • (1 : Config (n N) → Obs (n N))).prod) -
        e N p * expect (β N) (m N) ((u.map (A N)).prod * (t.map fun p => A N p - e N p • (1 : Config (n N) → Obs (n N))).prod) := by
    intro A hA e u t p N
    set T := (t.map fun p => A N p - e N p • (1 : Config (n N) → Obs (n N))).prod with hT
    have gT : T ∈ Good (n N) := good_list _ fun x hx => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
      exact (Good _).sub_mem (hA N q) ((Good _).smul_mem _ (good_const 1))
    have gu : ∀ v : Word, (v.map (A N)).prod ∈ Good (n N) := fun v => good_list _ fun x hx => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx; exact hA N q
    have e1 : (u.map (A N)).prod * ((p :: t).map fun p => A N p - e N p • (1 : Config (n N) → Obs (n N))).prod =
        ((u ++ [p]).map (A N)).prod * T - e N p • ((u.map (A N)).prod * T) := by
      rw [List.map_cons, List.prod_cons, ← hT, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc]
    rw [e1, expect_sub _ _ (good_mul (gu _) gT) (good_mul (gu _) gT)]
  intro l
  induction l with
  | nil =>
    intro u h _
    simpa using h [] (List.Sublist.refl _)
  | cons p t ih =>
    intro u h he
    have h1 := ih (u ++ [p]) (fun s hs => by simpa using h (p :: s) (hs.cons₂ p)) fun q hq => he q (by simp [hq])
    have h2 := ih u (fun s hs => h s (hs.cons p)) fun q hq => he q (by simp [hq])
    simp only [step hA, step hB]
    exact h1.sub ((he p (by simp)).mul h2)

/-! ## Ordered words with their own mean values -/

variable {tr : Trajectory}

/-- The mean value of an ordered field. -/
def meanO (R : Renormalization tr) (i N : ℕ) (V : Label) (f : Test) : ℂ :=
  expect (tr.β i N) (tr.m i N) fun U => order (R.smear i N V f U)

/-- The ordered field minus its mean value. -/
def fieldAO (R : Renormalization tr) (i N : ℕ) (V : Label) (f : Test) (U : Config (tr.size i N)) : Obs (tr.size i N) :=
  order (R.smear i N V f U) - algebraMap ℂ _ (meanO R i N V f)

/-- `corrA` with ordered fields. -/
def corrAO (R : Renormalization tr) (i N : ℕ) (l : Word) : ℂ :=
  expect (tr.β i N) (tr.m i N) fun U => (l.map fun p => fieldAO R i N p.1 p.2 U).prod

theorem corrAO_eq (R : Renormalization tr) (i N : ℕ) (l : Word) : corrAO R i N l = wordO R (meanO R) i N l := rfl

theorem corrA_eq (R : Renormalization tr) (i N : ℕ) (l : Word) :
    Xi.corrA R i N l = wordVal R (fun i N V f => expect (tr.β i N) (tr.m i N) (R.smear i N V f)) i N l := rfl

/-- **The bridge for one word**: at each large period the difference tends to 0 with the cutoff. Which periods are large may depend on the word. -/
def Near (_ : Trajectory) (F G : ℕ → ℕ → Word → ℂ) : Prop :=
  ∀ w : Word, Xi.SepA (Xi.tests w) → ∀ᶠ i in atTop, Tendsto (fun N => F i N w - G i N w) atTop (𝓝 0)

/-- Each fixed word in the labels `G` is bounded in the cutoff at each large period. -/
def WordsBounded (_ : Trajectory) (G : Set Label) (F : ℕ → ℕ → Word → ℂ) : Prop :=
  ∀ w : Word, (∀ p ∈ w, p.1 ∈ G) → Xi.SepA (Xi.tests w) → ∀ᶠ i in atTop, Bounded fun N => F i N w

theorem sepA_sublist {s w : Word} (h : s.Sublist w) (hw : Xi.SepA (Xi.tests w)) : Xi.SepA (Xi.tests s) :=
  ⟨fun f hf => hw.1 f ((h.map _).subset hf), hw.2.sublist (h.map _)⟩

theorem sep_one (p : Mark) : ∀ l : Word, (∀ q ∈ l, HasCompactSupport p.2 ∧ Disjoint (tsupport p.2) (tsupport q.2)) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ l, Sep δ p q
  | [], _ => ⟨1, one_pos, by simp⟩
  | q :: l, h => by
    obtain ⟨δ, h0, h1⟩ := sep_one p l fun q hq => h q (by simp [hq])
    obtain ⟨hc, hd⟩ := h q (by simp)
    obtain ⟨r, r0, hr⟩ := EMetric.exists_pos_forall_lt_edist hc (isClosed_tsupport _) hd
    refine ⟨min δ r, lt_min h0 (by exact_mod_cast r0), ?_⟩
    rintro q' hq' x hx y hy
    rcases List.mem_cons.1 hq' with rfl | hq'
    · have := hr x hx y hy
      rw [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist, dist_eq_norm] at this
      exact (min_le_right _ _).trans this.le
    · exact (min_le_left _ _).trans (h1 q' hq' x hx y hy)

theorem sepA_sep : ∀ l : Word, Xi.SepA (Xi.tests l) → ∃ δ : ℝ, 0 < δ ∧ l.Pairwise (Sep δ)
  | [], _ => ⟨1, one_pos, List.Pairwise.nil⟩
  | p :: l, h => by
    obtain ⟨δ, h0, h1⟩ := sepA_sep l (sepA_sublist (List.sublist_cons_self _ _) h)
    have h2 := List.pairwise_cons.1 h.2
    obtain ⟨δ', h0', h1'⟩ := sep_one p l fun q hq => ⟨h.1 _ (by simp [Xi.tests]), h2.1 _ (List.mem_map_of_mem hq)⟩
    refine ⟨min δ δ', lt_min h0 h0', List.pairwise_cons.2 ⟨fun q hq x hx y hy => (min_le_right _ _).trans (h1' q hq x hx y hy), ?_⟩⟩
    exact h1.imp fun hpq x hx y hy => (min_le_left _ _).trans (hpq x hx y hy)

theorem sepA_ball : ∀ l : Word, Xi.SepA (Xi.tests l) → ∃ ρ : ℝ, ∀ p ∈ l, tsupport p.2 ⊆ Metric.closedBall 0 ρ
  | [], _ => ⟨0, by simp⟩
  | p :: l, h => by
    obtain ⟨ρ, h1⟩ := sepA_ball l (sepA_sublist (List.sublist_cons_self _ _) h)
    obtain ⟨ρ', h2⟩ := (IsCompact.isBounded (h.1 p.2 (by simp [Xi.tests]))).subset_closedBall 0
    refine ⟨max ρ ρ', fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h2.trans (Metric.closedBall_subset_closedBall (le_max_right _ _))
    · exact (h1 q hq).trans (Metric.closedBall_subset_closedBall (le_max_left _ _))

/-- Compact disjoint supports are inside each large period box, at a positive distance. -/
theorem sepA_inside (tr : Trajectory) {l : Word} (h : Xi.SepA (Xi.tests l)) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ l.Pairwise (Sep δ) ∧ ∀ᶠ i in atTop, Inside tr i δ l := by
  obtain ⟨δ, h0, h1⟩ := sepA_sep l h
  obtain ⟨ρ, h2⟩ := sepA_ball l h
  refine ⟨min δ ε, lt_min h0 hε, min_le_right _ _, h1.imp fun hpq x hx y hy => (min_le_left _ _).trans (hpq x hx y hy), ?_⟩
  filter_upwards [tr.side_lim.eventually_ge_atTop (2 * (ρ + ε))] with i hi p hp x hx μ
  have a := h2 p hp hx
  rw [mem_closedBall_zero_iff] at a
  have b := PiLp.norm_apply_le x μ
  rw [Real.norm_eq_abs] at b
  linarith [min_le_right δ ε]

theorem near_of_contact {R R' : Renormalization tr} {z z' : ℕ → ℕ → Label → Test → ℂ} {G : Set Label}
    (h : ContactIsLowerN G R z R' z') (w : Word) (hG : ∀ p ∈ w, p.1 ∈ G) (hw : Xi.SepA (Xi.tests w)) :
    ∀ᶠ i in atTop, Tendsto (fun N => wordVal R z i N w - wordO R' z' i N w) atTop (𝓝 0) := by
  obtain ⟨δ, h0, -, hs, hi⟩ := sepA_inside tr hw 1 one_pos
  filter_upwards [h.tendsto, hi] with i h hi
  exact h δ w hG h0 hi hs

theorem good_order {n : ℕ} [NeZero n] {A : Config n → Obs n} (h : A ∈ Good n) : (fun U => order (A U)) ∈ Good n := by
  have : Good n ≤ (Good n).comap ((order (n := n)).compLeft (Config n)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨c, hc, w, rfl⟩
    have e : (order (n := n)).compLeft (Config n) (fun U => c U • w) = fun U => c U • order w := by
      funext U; simp [LinearMap.compLeft]
    change (order (n := n)).compLeft (Config n) (fun U => c U • w) ∈ Good n
    rw [e]; exact good_smul hc _
  exact this h

theorem near_mean_gen {R R' : Renormalization tr} {z z' : ℕ → ℕ → Label → Test → ℂ} {G : Set Label} (hv : ∀ i N, vac tr i N ≠ 0)
    (h : ContactIsLowerN G R z R' z') (b : WordsBounded tr G (wordVal R z)) (w : Word) (hG : ∀ p ∈ w, p.1 ∈ G)
    (hs : Xi.SepA (Xi.tests w)) : ∀ᶠ i in atTop, Close (fun N => Xi.corrA R i N w) fun N => corrAO R' i N w := by
  classical
  have all : ∀ᶠ i in atTop, ∀ s ∈ w.sublists.toFinset, Close (fun N => wordVal R z i N s) fun N => wordO R' z' i N s := by
    refine (Filter.eventually_all_finset _).2 fun s hs' => ?_
    have hw := List.mem_sublists.1 (List.mem_toFinset.1 hs')
    exact (near_of_contact h s (fun p hp => hG p (hw.subset hp)) (sepA_sublist hw hs)).and (b s (fun p hp => hG p (hw.subset hp)) (sepA_sublist hw hs))
  filter_upwards [all] with i all
  let A : ∀ N, Mark → Config (tr.size i N) → Obs (tr.size i N) := fun N p => R.smear i N p.1 p.2 - z i N p.1 p.2 • 1
  let B : ∀ N, Mark → Config (tr.size i N) → Obs (tr.size i N) := fun N p => (fun U => order (R'.smear i N p.1 p.2 U)) - z' i N p.1 p.2 • 1
  have hA : ∀ N p, A N p ∈ Good _ := fun N p =>
    (Good _).sub_mem (good_smear R i N _ _) ((Good _).smul_mem _ (good_const 1))
  have hB : ∀ N p, B N p ∈ Good _ := fun N p =>
    (Good _).sub_mem (good_order (good_smear R' i N _ _)) ((Good _).smul_mem _ (good_const 1))
  have wA : ∀ N w, wordVal R z i N w = expect (tr.β i N) (tr.m i N) (w.map (A N)).prod := fun N w => by
    unfold wordVal; congr 1; funext U; rw [list_eval]
    simp only [wordObs, A, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Algebra.algebraMap_eq_smul_one]
  have wB : ∀ N w, wordO R' z' i N w = expect (tr.β i N) (tr.m i N) (w.map (B N)).prod := fun N w => by
    unfold wordO; congr 1; funext U; rw [list_eval]
    simp only [B, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Algebra.algebraMap_eq_smul_one]
  have sub : ∀ s : Word, s.Sublist w → Close (fun N => wordVal R z i N s) fun N => wordO R' z' i N s := fun s hw =>
    all s (List.mem_toFinset.2 (List.mem_sublists.2 hw))
  let e : ℕ → Mark → ℂ := fun N p => wordVal R z i N [p]
  let e' : ℕ → Mark → ℂ := fun N p => wordO R' z' i N [p]
  have key := center_close (β := fun N => tr.β i N) (m := fun N => tr.m i N) hA hB e e' w []
    (fun s hs => by simpa only [List.nil_append, ← wA, ← wB] using sub s hs)
    (fun p hp => sub [p] (List.singleton_sublist.2 hp))
  convert key using 1
  · funext N
    unfold Xi.corrA
    congr 1
    funext U
    rw [List.map_nil, List.prod_nil, one_mul, list_eval]
    congr 2
    funext p
    have := wordVal_single R z (hv i N) p.1 p.2
    simp only [Renormalization.field, A, e, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Algebra.algebraMap_eq_smul_one, this, sub_smul]
    abel
  · funext N
    unfold corrAO
    congr 1
    funext U
    rw [List.map_nil, List.prod_nil, one_mul, list_eval]
    congr 2
    funext p
    have : wordO R' z' i N [p] = meanO R' i N p.1 p.2 - z' i N p.1 p.2 := by
      rw [wB, List.map_singleton, List.prod_singleton]
      exact expect_centred (hv i N) (good_order (good_smear R' i N p.1 p.2)) _
    simp only [fieldAO, B, e', Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Algebra.algebraMap_eq_smul_one, this, sub_smul]
    abel

/-! ## All labels -/

section labels
variable (R : Renormalization tr) (i N : ℕ)

theorem fieldAO_add (V W : Label) (f : Test) : fieldAO R i N (V + W) f = fieldAO R i N V f + fieldAO R i N W f := by
  have : meanO R i N (V + W) f = meanO R i N V f + meanO R i N W f := by
    unfold meanO
    rw [smear_add_left]
    simp only [Pi.add_apply, map_add]
    exact expect_add _ _ (good_order (good_smear R i N V f)) (good_order (good_smear R i N W f))
  funext U
  simp only [fieldAO, this, smear_add_left, Pi.add_apply, map_add]; abel

theorem fieldAO_smul (c : ℂ) (V : Label) (f : Test) : fieldAO R i N (c • V) f = c • fieldAO R i N V f := by
  have : meanO R i N (c • V) f = c * meanO R i N V f := by
    unfold meanO
    rw [smear_smul_left]
    simp only [Pi.smul_apply, map_smul]
    exact expect_smul _ _ c _
  funext U
  simp only [fieldAO, this, smear_smul_left, Pi.smul_apply, map_smul, map_mul, smul_sub]; rw [← Algebra.smul_def]

theorem good_fieldAO (V : Label) (f : Test) : fieldAO R i N V f ∈ Good (tr.size i N) :=
  (Good _).sub_mem (good_order (good_smear R i N V f)) (good_const _)

theorem corrAO_ev {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) :
    corrAO R i N (List.ofFn fun j => (V j, f j)) = ev i N fun j => fieldAO R i N (V j) (f j) := by
  unfold corrAO ev
  congr 1
  funext U
  rw [MultilinearMap.mkPiAlgebraFin_apply]
  refine Eq.trans ?_ (map_list_prod (Pi.evalRingHom (fun _ : Config (tr.size i N) => Obs (tr.size i N)) U) _).symm
  rw [List.map_ofFn, List.map_ofFn]
  rfl

theorem upd_leftO {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) (a : Fin k) (x : Label) :
    (fun j => fieldAO R i N (update V a x j) (f j)) = update (fun j => fieldAO R i N (V j) (f j)) a (fieldAO R i N x (f a)) := by
  funext j
  by_cases e : j = a
  · subst e; simp
  · simp [update_of_ne e]

theorem corrAO_add {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) (a : Fin k) (x y : Label) :
    corrAO R i N (List.ofFn fun j => (update V a (x + y) j, f j)) =
      corrAO R i N (List.ofFn fun j => (update V a x j, f j)) + corrAO R i N (List.ofFn fun j => (update V a y j, f j)) := by
  simp only [corrAO_ev, upd_leftO, fieldAO_add]
  exact ev_add i N _ (fun j => good_fieldAO R i N _ _) a (good_fieldAO R i N _ _) (good_fieldAO R i N _ _)

theorem corrAO_smul {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) (a : Fin k) (c : ℂ) (x : Label) :
    corrAO R i N (List.ofFn fun j => (update V a (c • x) j, f j)) = c * corrAO R i N (List.ofFn fun j => (update V a x j, f j)) := by
  simp only [corrAO_ev, upd_leftO, fieldAO_smul, ev_smul]

end labels

/-- **The bridge for the words of A with their own mean values**, from `ContactIsLower` and the boundedness of each fixed word. -/
theorem near_mean {R R' : Renormalization tr} {z z' : ℕ → ℕ → Label → Test → ℂ} {G : Set Label} (hv : ∀ i N, vac tr i N ≠ 0)
    (span : Submodule.span ℂ G = ⊤) (h : ContactIsLowerN G R z R' z') (b : WordsBounded tr G (wordVal R z)) :
    Near tr (Xi.corrA R) (corrAO R') := by
  intro w hs
  have ew : w = List.ofFn fun j => ((w.get j).1, (w.get j).2) := (List.ofFn_get w).symm
  have hs' : Xi.Sp fun j => (w.get j).2 := (Xi.sepA_tests w.get).1 (by rwa [List.ofFn_get])
  suffices H : ∀ V : Fin w.length → Label, ∀ᶠ i in atTop, Tendsto (fun N => Xi.corrA R i N (List.ofFn fun j => (V j, (w.get j).2)) -
      corrAO R' i N (List.ofFn fun j => (V j, (w.get j).2))) atTop (𝓝 0) by
    have := H fun j => (w.get j).1
    rwa [← ew] at this
  refine multi_ind _ G span (fun V hV => ?_) (fun V a => ?_) (fun V a x y hx hy => ?_) fun V a c x hx => ?_
  · refine (near_mean_gen hv h b _ ?_ ((Xi.sepA_tests fun j => (V j, (w.get j).2)).2 hs')).mono fun i hi => hi.1
    simpa [List.forall_mem_ofFn_iff] using hV
  · refine Eventually.of_forall fun i => ?_
    have e1 : ∀ N, Xi.corrA R i N (List.ofFn fun j => (update V a 0 j, (w.get j).2)) = 0 := fun N => by
      have := corr_smul_left R i N V (fun j => (w.get j).2) a 0 0
      rwa [zero_mul, smul_zero, ← Xi.corrA_ofFn] at this
    have e2 : ∀ N, corrAO R' i N (List.ofFn fun j => (update V a 0 j, (w.get j).2)) = 0 := fun N => by
      have := corrAO_smul R' i N V (fun j => (w.get j).2) a 0 0
      rwa [zero_mul, smul_zero] at this
    simp only [e1, e2, sub_zero]; exact tendsto_const_nhds
  · filter_upwards [hx, hy] with i hx hy
    have := hx.add hy
    rw [add_zero] at this
    refine this.congr fun N => ?_
    simp only [Xi.corrA_ofFn, corr_add_left, corrAO_add]; ring
  · filter_upwards [hx] with i hx
    have := hx.const_mul c
    rw [mul_zero] at this
    refine this.congr fun N => ?_
    simp only [Xi.corrA_ofFn, corr_smul_left, corrAO_smul]; ring

end LatticeDag.Ordered
