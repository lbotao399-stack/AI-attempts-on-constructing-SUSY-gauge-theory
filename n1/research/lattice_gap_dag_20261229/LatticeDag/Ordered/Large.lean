import LatticeDag.Ordered.Mean

/-!
# ManyFields, SeparatedWords, EuclideanWard for ordered fields

Each `..O` is the present leaf with the fields replaced by the ordered ones. `R'`, `R0'`, `z'` are the ordered data, `P.R`, `X.R0`, `z` the plain ones.
-/

open Filter Topology GoT Function MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01 LatticeDag.BoundsSplit LatticeDag.Compact
noncomputable section
namespace LatticeDag.Ordered
open LatticeDag.FieldNodes (Euclid)

variable {tr : Trajectory}

/-! ## ManyFields -/

theorem expect_zero {β m : ℝ} {n : ℕ} [NeZero n] : expect β m (0 : Config n → Obs n) = 0 := by simp [expect]

theorem smear_zero (R : Renormalization tr) (i N : ℕ) (V : Label) : R.smear i N V 0 = 0 := by
  simpa using smear_smul_right R i N 0 V 0

theorem wordVal_zero {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} (h0 : ∀ i N V, z i N V 0 = 0) (i N : ℕ) {w : Word}
    (h : ∃ p ∈ w, p.2 = 0) : wordVal R z i N w = 0 := by
  obtain ⟨⟨V, f⟩, hp, rfl⟩ := h
  have : wordObs R z i N w = 0 := by
    funext U
    exact List.prod_eq_zero (List.mem_map.2 ⟨_, hp, by simp [smear_zero, h0]⟩)
  rw [wordVal, this, expect_zero]

/-- **Leaf, ordered fields.** A product of any number of separated fields is bounded by the product of one factor for each field and one factor
for the volume. The constants depend on the labels, not on the number of fields, their distance `ε` or the period. Small periods do not matter. The threshold for the cutoff may depend on the word.
`FilledCellsO` allows any constant for one filled cell, here the power of `1/ε` is the point; there the cutoff does not depend on the word.
Source: Operators, Proposition 1 (11), stated in the limit of the cutoff, for the scalar of Products; for the averaged scalar #1913 §1 (4), (5) (paper, accepted conditionally in #1920). Owner: nobody. Closest merged: nothing found. -/
def ManyFieldsO (D : Notes tr) : Prop :=
  ∀ A : Finset Label, (∀ V ∈ A, V ∈ D.G) → ∃ (C : ℝ) (K r : ℕ), ∀ᶠ i in atTop, ∀ (ε : ℝ) (w : BoundsSplit.Word),
    0 < ε → ε ≤ 1 → (∀ p ∈ w, p.1 ∈ A) → BoundsSplit.Inside tr i ε w → w.Pairwise (BoundsSplit.Sep ε) →
    ∀ᶠ N in atTop, ‖wordO D.R D.z i N w‖ ≤
      Real.exp (C * tr.side i ^ 4) * (w.map fun p => C / ε ^ K * (Finset.range (r + 1)).sup (SchwartzMap.seminorm ℂ 0) p.2).prod

theorem sup_pos (r : ℕ) {f : Test} (hf : f ≠ 0) : 0 < (Finset.range (r + 1)).sup (SchwartzMap.seminorm ℂ 0) f := by
  refine lt_of_lt_of_le ?_ (Seminorm.le_def.1 (Finset.le_sup (f := SchwartzMap.seminorm ℂ 0) (Finset.mem_range.2 (Nat.succ_pos r))) f)
  refine lt_of_le_of_ne (apply_nonneg _ _) fun e => hf ?_
  ext x
  have := SchwartzMap.norm_le_seminorm ℂ f x
  rw [← e] at this
  exact norm_le_zero_iff.1 this

theorem prod_mono {f g : Mark → ℝ} : ∀ w : Word, (∀ p ∈ w, 0 ≤ f p ∧ f p ≤ g p) → 0 ≤ (w.map f).prod ∧ (w.map f).prod ≤ (w.map g).prod
  | [], _ => by simp
  | p :: w, h => by
    obtain ⟨a, b⟩ := prod_mono w fun q hq => h q (by simp [hq])
    obtain ⟨c, d⟩ := h p (by simp)
    simp only [List.map_cons, List.prod_cons]
    exact ⟨mul_nonneg c a, mul_le_mul d b a (c.trans d)⟩

/-- `ManyFields` from the bridge for words of bounded length. -/
theorem manyFields_of_words {D : Notes tr} {R z} (h0 : ∀ i N V, z i N V 0 = 0) (hc : ContactIsLowerN (tr := massless tr) D.G R z D.R D.z)
    (h : ManyFieldsO D) : FieldNodes.ManyFields (swap D R z) := by
  intro A hA
  obtain ⟨C, K, r, h⟩ := h A hA
  refine ⟨|C| + 1, K, r, ?_⟩
  filter_upwards [h, hc.tendsto, tr.side_lim.eventually_gt_atTop 0] with i h1 h2 hs ε w ε0 ε1 hw hi hp
  let σ : Test → ℝ := fun f => (Finset.range (r + 1)).sup (SchwartzMap.seminorm ℂ 0) f
  have σ0 : ∀ f, 0 ≤ σ f := fun f => apply_nonneg _ _
  have eK : 0 < ε ^ K := pow_pos ε0 K
  have c0 : ∀ c : ℝ, 0 ≤ c → ∀ p : Mark, 0 ≤ c / ε ^ K * σ p.2 := fun c hc p => mul_nonneg (div_nonneg hc eK.le) (σ0 _)
  by_cases hz : ∃ p ∈ w, p.2 = 0
  · refine Eventually.of_forall fun N => ?_
    change ‖wordVal R z i N w‖ ≤ _
    rw [wordVal_zero h0 i N hz, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (prod_mono w fun p _ => ⟨c0 (|C| + 1) (by positivity) p, le_rfl⟩).1
  push_neg at hz
  set b := Real.exp (|C| * tr.side i ^ 4) * (w.map fun p => |C| / ε ^ K * σ p.2).prod
  set b' := Real.exp ((|C| + 1) * tr.side i ^ 4) * (w.map fun p => (|C| + 1) / ε ^ K * σ p.2).prod with hb'
  have m := prod_mono (f := fun p => |C| / ε ^ K * σ p.2) (g := fun p => (|C| + 1) / ε ^ K * σ p.2) w fun p _ =>
    ⟨c0 _ (abs_nonneg C) p, mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) eK.le) (σ0 _)⟩
  have pos : 0 < (w.map fun p => (|C| + 1) / ε ^ K * σ p.2).prod := List.prod_pos fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact mul_pos (div_pos (by positivity) eK) (sup_pos r (hz p hp))
  have lt : b < b' := (mul_le_mul_of_nonneg_left m.2 (Real.exp_pos _).le).trans_lt
    (mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right (by linarith) (pow_pos hs 4))) pos)
  have le : Real.exp (C * tr.side i ^ 4) * (w.map fun p => C / ε ^ K * σ p.2).prod ≤ b := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, Real.abs_exp]
    refine mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) (le_of_eq ?_) (abs_nonneg _) (Real.exp_pos _).le
    clear * - eK σ0
    induction w with
    | nil => simp
    | cons p w ih =>
      simp only [List.map_cons, List.prod_cons, abs_mul, abs_div, abs_of_pos eK, abs_of_nonneg (σ0 p.2)]
      rw [ih]
  filter_upwards [h1 ε w ε0 ε1 hw hi hp, Metric.tendsto_nhds.1 (h2 ε w (fun p hp => hA _ (hw p hp)) ε0 hi hp) (b' - b) (by linarith)] with N x y
  rw [dist_zero_right] at y
  change ‖wordVal R z i N w‖ ≤ b'
  have := norm_add_le (wordO D.R D.z i N w) (wordVal R z i N w - wordO D.R D.z i N w)
  rw [add_sub_cancel] at this
  have x' := x.trans le
  linarith

/-! ## Each fixed word is bounded -/

theorem manyFields_of_ordered {D : Notes tr} {R z} (h0 : ∀ i N V, z i N V 0 = 0) (hc : ContactIsLower (tr := massless tr) D.G R z D.R D.z)
    (h : ManyFieldsO D) : FieldNodes.ManyFields (swap D R z) := manyFields_of_words h0 hc.bounded h

theorem bounded_many {D : Notes tr} (h : FieldNodes.ManyFields D) : WordsBounded (massless tr) D.G (wordVal D.R D.z) := by
  classical
  intro w hw hs
  obtain ⟨C, K, r, h⟩ := h (w.map Prod.fst).toFinset fun V hV => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hV); exact hw p hp
  obtain ⟨δ, h0, h1, hp, hi⟩ := sepA_inside (massless tr) hs 1 one_pos
  filter_upwards [h, hi] with i h hi
  exact ⟨_, h δ w h0 h1 (fun p hp => List.mem_toFinset.2 (List.mem_map_of_mem hp)) hi hp⟩

theorem wordVal_scale {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} (hz : ∀ i N V (c : ℂ) f, z i N V (c • f) = c * z i N V f)
    (i N : ℕ) (c : ℂ) (w : Word) : wordVal R z i N (w.map fun p => (p.1, c • p.2)) = c ^ w.length * wordVal R z i N w := by
  unfold wordVal
  rw [← expect_smul]
  congr 1
  funext U
  simp only [wordObs, Pi.smul_apply]
  induction w with
  | nil => simp
  | cons p w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [ih, smear_smul_right, hz, Pi.smul_apply, map_mul, ← Algebra.smul_def, ← smul_sub, smul_mul_smul_comm, pow_succ']

theorem bounded_mass {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr}
    (hz : ∀ i N V (c : ℂ) f, z i N V (c • f) = c * z i N V f) (hD : ∀ i N V (c : ℂ) f, D.z i N V (c • f) = c * D.z i N V f)
    (h : MassComparison R z D) (b : WordsBounded (massless tr) D.G (wordVal D.R D.z)) : WordsBounded tr D.G (wordVal R z) := by
  classical
  intro w hw hs
  obtain ⟨δ, h0, hp⟩ := sepA_sep w hs
  obtain ⟨ρ, hρ⟩ := sepA_ball w hs
  obtain ⟨r, h⟩ := h (w.map Prod.fst).toFinset w.length ρ δ (fun V hV => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hV); exact hw p hp) h0
  let σ : Mark → ℝ := fun p => ∑ j ∈ Finset.range (r + 1), SchwartzMap.seminorm ℂ 0 j p.2
  have σ0 : ∀ p, 0 ≤ σ p := fun p => Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  let M : ℝ := 1 + (w.map σ).sum
  have M0 : 0 < M := by
    have : 0 ≤ (w.map σ).sum := List.sum_nonneg fun x hx => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx; exact σ0 q
    simp only [M]; linarith
  set c : ℂ := ((M⁻¹ : ℝ) : ℂ) with hc
  have c0 : c ≠ 0 := by simp [hc, M0.ne']
  have sup : ∀ f : Test, tsupport (c • f : Test) ⊆ tsupport f := fun f => closure_mono (Function.support_const_smul_subset c f)
  have u : UnitWord (w.map Prod.fst).toFinset w.length r δ (Metric.closedBall 0 ρ) (w.map fun p => (p.1, c • p.2)) := by
    refine ⟨by simp, fun p hp => ?_, fun p hp => ?_, fun p hp j hj => ?_, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨q, hq, rfl⟩)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact (sup q.2).trans (hρ q hq)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      change SchwartzMap.seminorm ℂ 0 j (c • q.2) ≤ 1
      rw [map_smul_eq_mul, hc, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 M0).le, inv_mul_le_iff₀ M0, mul_one]
      have a : SchwartzMap.seminorm ℂ 0 j q.2 ≤ σ q := Finset.single_le_sum (f := fun j => SchwartzMap.seminorm ℂ 0 j q.2)
        (fun _ _ => apply_nonneg _ _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
      have b : σ q ≤ (w.map σ).sum := List.single_le_sum
        (fun x hx => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx; exact σ0 q) _ (List.mem_map_of_mem hq)
      simp only [M]; linarith
    · rw [List.pairwise_map]
      exact hp.imp fun h x hx y hy => h x (sup _ hx) y (sup _ hy)
  filter_upwards [h, b w hw hs] with i h ⟨K, hK⟩
  refine ⟨M ^ w.length + K, ?_⟩
  filter_upwards [h 1 one_pos, hK] with N h hK
  have e := h _ u
  rw [wordVal_scale hz, show wordVal D.R D.z i N (w.map fun p => (p.1, c • p.2)) = c ^ w.length * wordVal D.R D.z i N w from
    wordVal_scale (tr := massless tr) hD i N c w, ← mul_sub, norm_mul, norm_pow, hc, Complex.norm_real,
    Real.norm_of_nonneg (inv_pos.2 M0).le, inv_pow, inv_mul_le_iff₀ (pow_pos M0 _), mul_one] at e
  have := norm_add_le (wordVal R z i N w - wordVal D.R D.z i N w) (wordVal D.R D.z i N w)
  rw [sub_add_cancel] at this
  linarith

theorem tiedScalar_smul (R : Renormalization tr) (D : Notes tr) (hD : ∀ i N V (c : ℂ) f, D.z i N V (c • f) = c * D.z i N V f) (i N : ℕ) (V : Label)
    (c : ℂ) (f : Test) : tiedScalar R D i N V (c • f) = c * tiedScalar R D i N V f := by
  have := wordVal_scale (tr := massless tr) (R := D.R) (z := D.z) hD i N c [(V, f)]
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, zero_add, pow_one] at this
  simp only [tiedScalar, this, smear_smul_right, expect_smul, mul_sub]

/-! ## The words of A along a selection -/

variable {P : Programme}

theorem Near.along {F G : ℕ → ℕ → Word → ℂ} (h : Near P.tr F G) (s : Selection P.R) {q e : ℕ → ℕ} (hq : StrictMono q) (he : StrictMono e)
    {l : Xi.Word Label} (hl : Xi.SepA (Xi.tests l)) :
    ∀ᶠ i in atTop, Tendsto (fun N => F (s.p (q i)) (s.c (e N)) l - G (s.p (q i)) (s.c (e N)) l) atTop (𝓝 0) :=
  ((s.hp.comp hq).tendsto_atTop.eventually (h l hl)).mono fun _ hi => hi.comp (s.hc.comp he).tendsto_atTop

theorem tiny_of_tendsto {F : ℕ → ℕ → ℂ} (h : ∀ᶠ i in atTop, Tendsto (F i) atTop (𝓝 0)) : Xi.Tiny F := fun ε ε0 =>
  h.mono fun i hi => by simpa [dist_eq_norm] using Metric.tendsto_nhds.1 hi ε ε0

theorem Near.tiny {F G : ℕ → ℕ → Word → ℂ} (h : Near P.tr F G) (s : Selection P.R) {l : Xi.Word Label} (hl : Xi.SepA (Xi.tests l)) :
    Xi.Tiny fun i N => F (s.p i) (s.c N) l - G (s.p i) (s.c N) l :=
  tiny_of_tendsto (h.along s strictMono_id strictMono_id hl)

theorem iterLim_iff {F G : ℕ → ℕ → ℂ} (h : ∀ᶠ i in atTop, Tendsto (fun N => F i N - G i N) atTop (𝓝 0)) {c : ℂ} :
    Xi.IterLim F c ↔ Xi.IterLim G c := by
  constructor
  · rintro ⟨b, h1, h2⟩
    refine ⟨b, ?_, h2⟩
    filter_upwards [h1, h] with i a b'
    simpa using a.sub b'
  · rintro ⟨b, h1, h2⟩
    refine ⟨b, ?_, h2⟩
    filter_upwards [h1, h] with i a b'
    simpa using a.add b'

/-! ## SeparatedWords -/

/-- **Leaf, ordered fields.** The lattice words with separated supports come close to the integrals of the point functions, also if they are not
ordered in time. `Selection` gives this for time-ordered words only. The statement says `Tiny`: at a fixed period a word that is not
ordered in time need not converge along the given cutoffs. The leaf speaks of every selection. That its words converge along each convergent selection does not give `Tiny`:
let the difference be 1 for `N` in a set `A_i`, with infinite disjoint sets `A_i`, and 0 otherwise. So a proof first thins the trajectory until all words converge, as the notes do and the root allows. The note turns points at equal times into points at
different times by a rotation, so it assumes zero vacuum energy: the premises `Energy.Choice P.tr` and `Energy.BoxFlux P n` in `Leaves`. The node `VacuumEnergyZero` is proved with this leaf and must not be used.
Source: OA Schedule operators, Lemma 2 (b) (24), (25); OA Schedule limits, Theorem in §1. Owner: nobody. Closest merged:
`actualNativeRow_locality`; locality of one operator limit, without point functions. -/
def SeparatedWordsO (P : Programme) (R' : Renormalization P.tr) (E : Euclid P) : Prop :=
  ∀ (s : Selection P.R) (k : ℕ) (V : Fin k → Label) (f : Fin k → Test), Xi.Sp f →
    Xi.Tiny fun i N => corrAO R' (s.p i) (s.c N) (List.ofFn fun j => (V j, f j)) - ∫ x : Fin k → E4, E.G s k x V * ∏ j, f j (x j)

theorem separatedWords_of_ordered {R' : Renormalization P.tr} {E : Euclid P} (h : Near P.tr (Xi.corrA P.R) (corrAO R')) (n : SeparatedWordsO P R' E) :
    Xi.SeparatedWords P E := by
  intro s k V f hf
  refine ((h.tiny s ((Xi.sepA_tests fun j => (V j, f j)).2 hf)).add (n s k V f hf)).congr fun i N => ?_
  rw [Xi.corrA_ofFn]; ring

/-! ## EuclideanWard: the twin is the same statement -/

/-- `Xi.IsLimitA` for the words of ordered fields. -/
def IsLimitAO (s : Selection P.R) (R' : Renormalization P.tr) (q e : ℕ → ℕ) (ω : Xi.Word (P.limit s).T.L → ℂ) : Prop :=
  ∀ l : Xi.Word Label, Xi.SepA (Xi.tests l) →
    Xi.IterLim (fun i N => corrAO R' (s.p (q i)) (s.c (e N)) l) (ω (l.map fun p => ((P.limit s).read p.1, p.2)))

/-- Plain and ordered words have the same limits. -/
theorem isLimitA_iff {R' : Renormalization P.tr} (h : Near P.tr (Xi.corrA P.R) (corrAO R')) (s : Selection P.R) {q e : ℕ → ℕ} (hq : StrictMono q)
    (he : StrictMono e) (ω : Xi.Word (P.limit s).T.L → ℂ) : Xi.IsLimitA s q e ω ↔ IsLimitAO s R' q e ω :=
  forall₂_congr fun _ hl => iterLim_iff (h.along s hq he hl)

/-- **Leaf, ordered fields.** The flux of each supercurrent around one field is the variation of the field. That the total variation of a
separated word is zero is not part of the leaf; `total_of_chargeAction` proves it. Zero vacuum energy is needed: with energy density
`e ≠ 0` the flux of `J̄` around `J` alone is a multiple of `e`, and the centered variation has mean zero. `read` has to be surjective, because `ω` is
determined by the lattice only on labels of lattice fields.
Source: OA Schedule symmetry, Lemma 1 (a), Theorem 1 (2). Owner: upstream, #1665 (measured Ward words) and #1718
(ordered local charge products) for parts at a cutoff. Closest merged: `originalU11RawFluxFromActual851`, a construction in one Hilbert
space without lattice, cutoff function or current.
In `final_of_small` it is no hypothesis: it follows from the leaves `WardBesideHalf` and `OuterDecayHalf` (`Split/WardHalf.lean`, `euclideanWardO_of_ward` in `Split/Ward.lean`). -/
def EuclideanWardO (P : Programme) (R' : Renormalization P.tr) : Prop :=
  ∀ s : Selection P.R, Surjective (P.limit s).read → EnergyZero (P.limit s).T → ∀ (q e : ℕ → ℕ) (ω : Xi.Word (P.limit s).T.L → ℂ), StrictMono q →
    StrictMono e → IsLimitAO s R' q e ω → ∀ α,
      Xi.Ward (P.limit s).T ω (fun μ => (P.limit s).T.J μ α) ((P.limit s).T.δ α) ∧
      Xi.Ward (P.limit s).T ω (fun μ => (P.limit s).T.Jb μ α) ((P.limit s).T.δb α)

theorem euclideanWard_iff {R' : Renormalization P.tr} (h : Near P.tr (Xi.corrA P.R) (corrAO R')) : Xi.EuclideanWard P ↔ EuclideanWardO P R' :=
  forall₃_congr fun s _ _ => forall₃_congr fun _ _ ω => forall₂_congr fun hq he => imp_congr_left (isLimitA_iff h s hq he ω)

/-! ## Mass zero -/

/-- A renormalization at mass zero. The type speaks of the mass only through the trajectory. -/
def atZero (R : Renormalization tr) : Renormalization (massless tr) := ⟨R.ren, R.ren_dim, R.ren_bound⟩

theorem corr0_atZero (X : Xi.Auxiliary P) (i N : ℕ) (l : Xi.Word Label) : Xi.corr0 X i N l = Xi.corrA (atZero X.R0) i N l := rfl

end LatticeDag.Ordered
