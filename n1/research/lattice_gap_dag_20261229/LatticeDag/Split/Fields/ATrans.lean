import LatticeDag.Split.Fields.PLocal

/-!
# `Translations` from the estimate for A and exact translations by the mesh
-/

noncomputable section
namespace LatticeDag.Split
open Filter Topology Function MeasureTheory Complex GoT LatticeGap LatticeGap.Xi Xi Compact BoundsSplit FieldNodes
open scoped ContDiff

/-- **Leaf, routine.** Finite lattice, true for all data. The correlation functions of A do not change under a translation by a vector of the mesh, as long as
the supports stay inside the box. It follows from `LatticeMove.corr_translate` in `lattice_moves_20261230` (upstream).
[OA overlap_schedule_translations_dec26.md §1 (3)] -/
def LatticeTranslation {tr : Trajectory} (R : Renormalization tr) : Prop :=
  ∀ (i N k : ℕ) (V : Fin k → Label) (f : Fin k → Test) (d : Fin 4 → ℤ), (∀ j, ∀ x ∈ tsupport (f j), ∀ μ, |x μ| < tr.side i / 2) →
    (∀ j, ∀ x ∈ tsupport (shiftT (meshVec (tr.a N) d) (f j)), ∀ μ, |x μ| < tr.side i / 2) →
      R.corr i N V (fun j => shiftT (meshVec (tr.a N) d) (f j)) = R.corr i N V f

theorem corrA_shift_limit {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr} (hA : Leaves R z D)
    (hT : LatticeTranslation R) {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) (v : E4) (h : Sp f) :
    ∀ᶠ i in atTop, Tendsto (fun N => R.corr i N V (fun j => shiftT v (f j)) - R.corr i N V f) atTop (𝓝 0) := by
  refine shift_limit (multiA R) tr.a_pos tr.a_lim isOpen_univ isOpen_ne (fun k V K hK _ hW => boundA hA V hK fun i j l =>
    Set.disjoint_left.2 fun x hx hy => hW i j l (Set.mk_mem_prod hx hy) rfl) ?_ V f v h.1 (fun _ => Set.subset_univ _) (fun _ => Set.subset_univ _) ?_
  · intro k V K hK _
    choose ρ hρ using fun j => (hK j).isBounded.subset_closedBall 0
    obtain ⟨r, hr⟩ := (Set.finite_range ρ).bddAbove
    filter_upwards [tr.side_lim.eventually_ge_atTop (2 * r + 1)] with i hi
    have ins : ∀ j, ∀ x ∈ K j, ∀ μ, |x μ| < tr.side i / 2 := fun j x hx μ => by
      have h1 := mem_closedBall_zero_iff.1 (hρ j hx)
      have h2 := hr ⟨j, rfl⟩
      have h3 : |x μ| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x μ
      linarith
    exact Eventually.of_forall fun N d f h1 h2 => hT i N k V f d (fun j x hx => ins j x (h1 j hx)) fun j x hx => ins j x (h2 j hx)
  · intro i j l p hp e
    rw [tsupport_shiftT, tsupport_shiftT] at hp
    refine Set.disjoint_left.1 (h.2 i j l.ne) hp.1 ?_
    have := hp.2
    simp only [Set.mem_preimage, ← e] at this
    exact this

theorem sp_of_ordered {k : ℕ} {f : Fin k → Test} (h : TimeOrdered f) : Sp f :=
  ⟨h.1, fun i j n => Set.disjoint_left.2 fun x hi hj => by
    rcases lt_or_gt_of_ne n with l | l
    · exact lt_irrefl _ (h.2 i j l x hi x hj)
    · exact lt_irrefl _ (h.2 j i l x hj x hi)⟩

/-- The selection converges for words ordered in time. -/
theorem iterLim_S {tr : Trajectory} {R : Renormalization tr} (s : Selection R) {k : ℕ} (V : Fin k → Label) {f : Fin k → Test} (h : TimeOrdered f) :
    IterLim (fun i N => R.corr (s.p i) (s.c N) V f) (s.S k V f) := by
  obtain ⟨box, hb⟩ := s.limit
  exact ⟨fun i => box i k V f, (hb k V f h).1, (hb k V f h).2⟩

theorem ordered_shift {k : ℕ} {f : Fin k → Test} (h : TimeOrdered f) (v : E4) : TimeOrdered fun j => shiftT v (f j) := by
  refine ⟨fun j => ?_, fun i j l x hx y hy => ?_⟩
  · change IsCompact _
    rw [tsupport_shiftT]
    exact (Homeomorph.subRight v).isClosedEmbedding.isCompact_preimage (h.1 j).isCompact
  · rw [tsupport_shiftT] at hx hy
    have := h.2 i j l _ hx _ hy
    simpa using this

/-- The limit on words ordered in time is invariant under all translations. OA overlap_schedule_translations_dec26.md, Theorem (1). -/
theorem schwinger_shift {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr} (hA : Leaves R z D)
    (hT : LatticeTranslation R) (s : Selection R) {k : ℕ} (V : Fin k → Label) {f : Fin k → Test} (h : TimeOrdered f) (v : E4) :
    s.S k V (fun j => shiftT v (f j)) = s.S k V f :=
  eq_of_tiny (iterLim_S s V (ordered_shift h v)) (iterLim_S s V h) ((Tiny.of_tendsto (corrA_shift_limit hA hT V f v (sp_of_ordered h))).sub s.hp s.hc)

/-! ## Continuous functions are determined by tests that are ordered in time -/

theorem dens_int {k : ℕ} {g : (Fin k → E4) → ℂ} (hg : ContinuousOn g {x | Injective x}) {f : Fin k → Test} (hf : Sp f) :
    Integrable fun x : Fin k → E4 => g x * ∏ j, f j (x j) := by
  refine (integrableOn_iff_integrable_of_support_subset (s := box f) fun x hx => ?_).mp ?_
  · by_contra n
    exact hx (by beta_reduce; rw [prod_out n, mul_zero])
  · exact ContinuousOn.integrableOn_compact (box_compact hf) ((hg.mono (box_inj hf)).mul (prod_smooth f).continuous.continuousOn)

theorem zero_of_ordered {k : ℕ} {g : (Fin k → E4) → ℂ} (hg : ContinuousOn g {x | Injective x})
    (h : ∀ f : Fin k → Test, TimeOrdered f → ∫ x : Fin k → E4, g x * ∏ j, f j (x j) = 0) {x₀ : Fin k → E4}
    (hx : ∀ a b, a < b → x₀ a 0 < x₀ b 0) : g x₀ = 0 := by
  by_contra ne
  have inj : ∀ x : Fin k → E4, (∀ a b, a < b → x a 0 < x b 0) → Injective x := fun x hx a b e => by
    rcases lt_trichotomy a b with l | l | l
    · have := hx a b l; rw [e] at this; exact (lt_irrefl _ this).elim
    · exact l
    · have := hx b a l; rw [e] at this; exact (lt_irrefl _ this).elim
  have ca : ContinuousAt g x₀ := hg.continuousAt ((injective_open k).mem_nhds (inj _ hx))
  have oo : ∀ᶠ x in 𝓝 x₀, ∀ a b : Fin k, a < b → x a 0 < x b 0 := by
    refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
    by_cases l : a < b
    · have h1 : ContinuousAt (fun x : Fin k → E4 => x a 0) x₀ :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp (continuous_apply a)).continuousAt
      have h2 : ContinuousAt (fun x : Fin k → E4 => x b 0) x₀ :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp (continuous_apply b)).continuousAt
      exact (h1.eventually_lt h2 (hx a b l)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (l h).elim
  have ev : ∀ᶠ x in 𝓝 x₀, (∀ a b : Fin k, a < b → x a 0 < x b 0) ∧ ‖g x - g x₀‖ < ‖g x₀‖ / 2 :=
    oo.and (((ca.sub continuousAt_const).norm.eventually_lt continuousAt_const (by simpa using ne)))
  obtain ⟨ε, hε, ball⟩ := Metric.eventually_nhds_iff.1 ev
  have cl : ∀ x : Fin k → E4, (∀ j, dist (x j) (x₀ j) ≤ ε / 2) → (∀ a b : Fin k, a < b → x a 0 < x b 0) ∧ ‖g x - g x₀‖ < ‖g x₀‖ / 2 :=
    fun x hx => ball ((dist_pi_le_iff (by positivity)).2 hx |>.trans_lt (by linarith))
  let b (j : Fin k) : ContDiffBump (x₀ j) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have cs (j) : HasCompactSupport fun x => ((b j).normed volume x : ℂ) :=
    (b j).hasCompactSupport_normed.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
  let f (j : Fin k) : Test := (cs j).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (b j).contDiff_normed)
  have fe (j x) : f j x = ((b j).normed volume x : ℂ) := rfl
  have fs (j) : tsupport (f j) ⊆ Metric.closedBall (x₀ j) (ε / 2) := by
    have : tsupport (f j) ⊆ tsupport ((b j).normed volume) := closure_mono fun x hx => by
      intro q; exact hx (by rw [fe, q, ofReal_zero])
    rwa [(b j).tsupport_normed_eq] at this
  have tf : TimeOrdered f := by
    refine ⟨cs, fun i j l y hy w hw => ?_⟩
    have := (cl (update (update x₀ i y) j w) fun a => ?_).1 i j l
    · rwa [update_of_ne l.ne, update_self, update_self] at this
    · by_cases q : a = j
      · subst q; rw [update_self]; exact fs a hw
      · rw [update_of_ne q]
        by_cases q' : a = i
        · subst q'; rw [update_self]; exact fs a hy
        · rw [update_of_ne q', dist_self]; positivity
  have sf := sp_of_ordered tf
  have z := h f tf
  let p : (Fin k → E4) → ℝ := fun x => ∏ j, (b j).normed volume (x j)
  have pe (x : Fin k → E4) : ∏ j, f j (x j) = (p x : ℂ) := by simp only [fe, p, ofReal_prod]
  have p0 (x) : 0 ≤ p x := Finset.prod_nonneg fun j _ => (b j).nonneg_normed _
  have p1 : ∫ x, p x = 1 := by
    rw [integral_fintype_prod_eq_prod]
    exact Finset.prod_eq_one fun j _ => (b j).integral_normed
  have pc : Continuous fun x : Fin k → E4 => ∏ j, f j (x j) := (prod_smooth f).continuous
  have pi' : Integrable fun x : Fin k → E4 => ∏ j, f j (x j) :=
    pc.integrable_of_hasCompactSupport (HasCompactSupport.intro (box_compact sf) fun x hx => prod_out hx)
  have ip : Integrable p := by
    have := pi'.re
    refine this.congr (Eventually.of_forall fun x => ?_)
    beta_reduce; rw [pe]; exact ofReal_re _
  have d : g x₀ = -∫ x : Fin k → E4, (g x - g x₀) * ∏ j, f j (x j) := by
    simp only [sub_mul]
    rw [integral_sub (dens_int hg sf) (pi'.const_mul _), z, integral_const_mul]
    have io : ∫ x, (p x : ℂ) = ((∫ x, p x : ℝ) : ℂ) := integral_ofReal
    simp only [pe]
    rw [io, p1]; simp
  have bd : ‖g x₀‖ ≤ ‖g x₀‖ / 2 := by
    conv_lhs => rw [d, norm_neg]
    calc _ ≤ ∫ x, ‖g x₀‖ / 2 * p x := by
          refine norm_integral_le_of_norm_le (ip.const_mul _) (Eventually.of_forall fun x => ?_)
          rw [norm_mul, pe, norm_real, Real.norm_of_nonneg (p0 x)]
          by_cases m : x ∈ box f
          · exact mul_le_mul_of_nonneg_right (cl x fun j => fs j (m j trivial)).2.le (p0 x)
          · have : p x = 0 := by have := pe x; rw [prod_out m] at this; exact_mod_cast this.symm
            rw [this]; simp
      _ = _ := by rw [integral_const_mul, p1, mul_one]
  have : 0 < ‖g x₀‖ := norm_pos_iff.2 ne
  linarith

/-! ## From ordered points to all distinct points -/

/-- Smooth functions with the signs of the statistics. This is `PointClauses` without the connection with `S`. -/
structure Signed (G : Points) (o : Ops) : Prop where
  smooth : ∀ k V, ContDiffOn ℝ ∞ (fun x => G k x V) {x | Injective x}
  even : ∀ k (i j : Fin k), i.val + 1 = j.val → ∀ V x, Injective x → o.par (V i) = V i →
    G k (x ∘ Equiv.swap i j) (V ∘ Equiv.swap i j) = G k x V
  odd : ∀ k (i j : Fin k), i.val + 1 = j.val → ∀ V x, Injective x → o.par (V i) = -V i →
    o.par (V j) = -V j → G k (x ∘ Equiv.swap i j) (V ∘ Equiv.swap i j) = -G k x V

theorem signed {S : Schwinger} {G : Points} {o : Ops} (h : PointClauses S G o) : Signed G o := ⟨h.smooth, h.even, h.odd⟩

/-- Two such functions that agree at points ordered in time agree at all distinct points. -/
theorem eq_of_ordered {G G' : Points} {o : Ops} (h : Signed G o) (h' : Signed G' o)
    (e : ∀ k (V : Fin k → Label) (x : Fin k → E4), (∀ a b, a < b → x a 0 < x b 0) → G k x V = G' k x V) :
    ∀ k (V : Fin k → Label) (x : Fin k → E4), Injective x → G k x V = G' k x V := by
  let D : Points := fun k x => match k, x with
    | 0, _ => MultilinearMap.constOfIsEmpty ℂ _ 1
    | k + 1, x => G (k + 1) x - G' (k + 1) x
  let S : Schwinger := fun k V f => ∫ x : Fin k → E4, D k x V * ∏ j, f j (x j)
  have pc : PointClauses S D o := by
    refine ⟨fun V f => ?_, fun k V => ?_, fun k V f _ => rfl, ?_, ?_⟩
    · simp [S, D, integral_unique, Measure.real, volume_pi, Measure.pi_of_empty]
    · cases k with
      | zero => exact contDiffOn_const
      | succ k => exact (h.smooth _ V).sub (h'.smooth _ V)
    · intro k i j ij V x hx hV
      cases k with
      | zero => exact i.elim0
      | succ k => change G _ _ _ - G' _ _ _ = G _ _ _ - G' _ _ _; rw [h.even _ i j ij V x hx hV, h'.even _ i j ij V x hx hV]
    · intro k i j ij V x hx hV hV'
      cases k with
      | zero => exact i.elim0
      | succ k => change G _ _ _ - G' _ _ _ = -(G _ _ _ - G' _ _ _); rw [h.odd _ i j ij V x hx hV hV', h'.odd _ i j ij V x hx hV hV']; ring
  have n := null_of_ordered pc ⊤ (fun _ _ => trivial) fun k i V x _ hx => by
    cases k with
    | zero => exact i.elim0
    | succ k => change G _ _ _ - G' _ _ _ = 0; rw [e _ V x hx, sub_self]
  intro k V x hx
  cases k with
  | zero => exact e 0 V x fun a => a.elim0
  | succ k =>
    have := (n (show V 0 ∈ ⊤ from trivial)) (k + 1) 0 V x hx
    rw [update_eq_self] at this
    exact sub_eq_zero.1 this

variable {P : Programme} {E : Euclid P}

/-- **`Translations`** from `PointFunctions`, the leaves of `Bounds.lean` and exact translations on the lattice. -/
theorem translations {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr} (hA : Leaves P.R z D) (hT : LatticeTranslation P.R)
    (pt : PointFunctions P E) : Translations P E := by
  intro s k y x V hx
  have h := pt s
  have pre : ∀ k (x : Fin k → E4), Injective x → Injective fun j => x j + y := fun k x hx a b e => hx (add_right_cancel e)
  have cont : ∀ k, Continuous fun x : Fin k → E4 => fun j => x j + y := fun k => by fun_prop
  refine eq_of_ordered (G := fun k x => E.G s k fun j => x j + y) (o := E.o s) ⟨fun k V => ?_, fun k i j ij V x hx hV => ?_,
    fun k i j ij V x hx hV hV' => ?_⟩ (signed h) (fun k V x hx => ?_) k V x hx
  · refine (h.smooth k V).comp (t := {x | Injective x}) (f := fun x : Fin k → E4 => fun j => x j + y) ?_ fun x hx => pre k x hx
    exact (contDiff_pi.2 fun j => (contDiff_apply ℝ E4 j).add contDiff_const).contDiffOn
  · exact h.even k i j ij V _ (pre k x hx) hV
  · exact h.odd k i j ij V _ (pre k x hx) hV hV'
  · refine sub_eq_zero.1 (zero_of_ordered (g := fun x => E.G s k (fun j => x j + y) V - E.G s k x V) ?_ (fun f hf => ?_) hx)
    · refine ContinuousOn.sub ?_ (h.smooth k V).continuousOn
      exact (h.smooth k V).continuousOn.comp (cont k).continuousOn fun x hx => pre k x hx
    · have c1 : ContinuousOn (fun x : Fin k → E4 => E.G s k (fun j => x j + y) V) {x | Injective x} :=
        (h.smooth k V).continuousOn.comp (cont k).continuousOn fun x hx => pre k x hx
      simp only [sub_mul]
      rw [integral_sub (dens_int c1 (sp_of_ordered hf)) (dens_int (h.smooth k V).continuousOn (sp_of_ordered hf)), ← h.kernel k V f hf,
        ← schwinger_shift hA hT s V hf y, h.kernel k V _ (ordered_shift hf y), sub_eq_zero]
      refine Eq.trans ?_ (integral_add_right_eq_self (μ := (volume : Measure (Fin k → E4)))
        (fun x => E.G s k x V * ∏ j, shiftT y (f j) (x j)) (fun _ => y))
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [shiftT_apply, Pi.add_apply, add_sub_cancel_right]
      rfl

end LatticeDag.Split
