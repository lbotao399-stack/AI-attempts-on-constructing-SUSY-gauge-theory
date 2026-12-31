import Recon.Stmt.Tube
import Recon.Stmt.Points

/-! # `TubeContinuation` from its nodes -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

/-- The open set of points at positive, strictly increasing times. -/
def later (k : ℕ) : Set (Fin k → E4) := {x | (∀ i j, i < j → x i 0 < x j 0) ∧ ∀ j, 0 < x j 0}

theorem later_open (k : ℕ) : IsOpen (later k) := by
  have c (j : Fin k) : Continuous fun x : Fin k → E4 => x j 0 := by fun_prop
  have e : later k = (⋂ i, ⋂ j, {x | i < j → x i 0 < x j 0}) ∩ ⋂ j, {x | 0 < x j 0} := by
    ext x; simp [later]
  rw [e]
  refine (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_).inter
    (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (c j))
  by_cases h : i < j
  · simpa [h] using isOpen_lt (c i) (c j)
  · simp [h]

theorem later_inj {k : ℕ} {x : Fin k → E4} (h : ∀ i j, i < j → x i 0 < x j 0) : Function.Injective x := by
  intro i j e
  rcases lt_trichotomy i j with l | l | l
  · exact absurd (h i j l) (by rw [e]; exact lt_irrefl _)
  · exact l
  · exact absurd (h j i l) (by rw [e]; exact lt_irrefl _)

theorem euclid_mem' {k : ℕ} {x : Fin k → E4} (h : ∀ i j, i < j → x i 0 < x j 0) : euclid x ∈ tube k := by
  intro i j ij
  have := h i j (by rw [Fin.lt_def]; omega)
  have e (s : Fin 3) (l : Fin k) : (euclid x l s.succ).im = 0 := by simp [euclid, Fin.succ_ne_zero]
  constructor
  · simp [euclid]; exact this
  · simp only [Complex.sub_im, e, sub_zero]
    simp [euclid]; exact pow_pos (sub_pos.mpr this) 2

theorem euclid_memP {k : ℕ} {x : Fin k → E4} (h : x ∈ later k) : euclid x ∈ tubeP k := by
  have e : (Fin.cons 0 (euclid x) : Fin (k + 1) → Fin 4 → ℂ) = euclid (Fin.cons 0 x : Fin (k + 1) → E4) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · funext μ; simp [euclid]
    · funext μ; simp [euclid]
  rw [tubeP, Set.mem_setOf_eq, e]
  refine euclid_mem' fun i j ij => ?_
  revert ij
  refine Fin.cases (fun ij => ?_) (fun j ij => ?_) j
  · exact absurd ij (Fin.not_lt_zero _)
  · revert ij
    refine Fin.cases (fun _ => ?_) (fun i ij => ?_) i
    · simpa using h.2 j
    · simpa using h.1 i j (Fin.succ_lt_succ_iff.mp ij)

theorem euclid_continuous {k : ℕ} : Continuous (euclid : (Fin k → E4) → _) := by
  refine continuous_pi fun j => continuous_pi fun μ => ?_
  by_cases h : μ = 0
  · simp only [euclid, h, if_true]; fun_prop
  · simp only [euclid, h, if_false]; fun_prop

/-- A continuous function is zero if all its integrals against products of test functions are zero. -/
theorem zero_of_products {k : ℕ} {O : Set (Fin k → E4)} (hO : IsOpen O) {F : (Fin k → E4) → ℂ} (hF : ContinuousOn F O)
    (h : ∀ f : Fin k → Test, (∀ j, HasCompactSupport (f j)) → (Set.univ.pi fun j => tsupport (f j)) ⊆ O →
      ∫ x, F x * ∏ j, f j (x j) = 0) : ∀ x ∈ O, F x = 0 := by
  intro a ha
  by_contra n
  have cF : ContinuousAt F a := hF.continuousAt (hO.mem_nhds ha)
  have pos : ∀ᶠ x in 𝓝 a, 0 < (conj (F a) * F x).re := by
    have c : ContinuousAt (fun x => (conj (F a) * F x).re) a :=
      Complex.continuous_re.continuousAt.comp (continuousAt_const.mul cF)
    refine c.eventually (lt_mem_nhds ?_)
    show 0 < (conj (F a) * F a).re
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_pos.mpr n
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff_ball.mp (pos.and (hO.mem_nhds ha))
  have r2 : 0 < r / 4 := by positivity
  let b (j : Fin k) : ContDiffBump (a j) := ⟨r / 4, r / 2, r2, by linarith⟩
  have fe (j : Fin k) : ∃ f : Test, ∀ x, f x = ((b j x : ℝ) : ℂ) :=
    ⟨HasCompactSupport.toSchwartzMap (f := fun x => ((b j x : ℝ) : ℂ)) ((b j).hasCompactSupport.comp_left (g := Complex.ofReal) rfl)
      (Complex.ofRealCLM.contDiff.comp (b j).contDiff), fun _ => rfl⟩
  choose f hf using fe
  have fs (j) : tsupport (f j) ⊆ Metric.closedBall (a j) (r / 2) := by
    have e : (f j : E4 → ℂ) = fun x => ((b j x : ℝ) : ℂ) := funext (hf j)
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    have : b j x ≠ 0 := by
      intro z; exact hx (by rw [e]; simp [z])
    have m : x ∈ Function.support (b j) := this
    rw [(b j).support_eq] at m
    exact Metric.ball_subset_closedBall m
  have sub : (Set.univ.pi fun j => tsupport (f j)) ⊆ Metric.ball a r := by
    intro x hx
    rw [Metric.mem_ball]
    refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).mpr fun j => fs j (hx j trivial)) (by linarith)
  have cf (j) : HasCompactSupport (f j) := (isCompact_closedBall (a j) (r / 2)).of_isClosed_subset (isClosed_tsupport _) (fs j)
  have z := h f cf (sub.trans fun x hx => (hr x hx).2)
  have pe (x : Fin k → E4) : ∏ j, f j (x j) = ((∏ j, b j (x j) : ℝ) : ℂ) := by simp [hf]
  have out (x : Fin k → E4) (hx : x ∉ Metric.ball a r) : (∏ j, b j (x j) : ℝ) = 0 := by
    apply Classical.byContradiction; intro q
    refine hx (sub fun j _ => subset_tsupport _ ?_)
    rw [Function.mem_support, hf]
    exact_mod_cast (Finset.prod_ne_zero_iff.mp q j (Finset.mem_univ j))
  -- the function under the integral, after multiplication by the conjugate value
  let g : (Fin k → E4) → ℝ := fun x => (conj (F a) * F x).re * ∏ j, b j (x j)
  have g0 : ∀ x, 0 ≤ g x := fun x => by
    by_cases hx : x ∈ Metric.ball a r
    · exact mul_nonneg (hr x hx).1.le (Finset.prod_nonneg fun j _ => (b j).nonneg)
    · simp [g, out x hx]
  have K : IsCompact (Set.univ.pi fun j => tsupport (f j)) := isCompact_univ_pi cf
  have cp : Continuous fun x : Fin k → E4 => ∏ j, b j (x j) :=
    continuous_finsetProd _ fun j _ => (b j).continuous.comp (continuous_apply j)
  have cG : Continuous fun x => F x * ((∏ j, b j (x j) : ℝ) : ℂ) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ Set.univ.pi fun j => tsupport (f j)
    · exact (hF.continuousAt (hO.mem_nhds (hr x (sub hx)).2)).mul (Complex.continuous_ofReal.comp cp).continuousAt
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [K.isClosed.isOpen_compl.mem_nhds hx] with y hy
      have : ∏ j, f j (y j) = 0 := by
        simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hy
        obtain ⟨j, hj⟩ := hy
        exact Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_notMem_tsupport (f := f j) hj)
      rw [← pe, this, mul_zero]
  have sG : HasCompactSupport fun x => F x * ((∏ j, b j (x j) : ℝ) : ℂ) := by
    refine HasCompactSupport.intro K fun x hx => ?_
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
    obtain ⟨j, hj⟩ := hx
    rw [← pe, Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_notMem_tsupport (f := f j) hj), mul_zero]
  have ge : g = fun x => (conj (F a) * (F x * ((∏ j, b j (x j) : ℝ) : ℂ))).re := by
    funext x; rw [← mul_assoc, Complex.re_mul_ofReal]
  have cg : Continuous g := by rw [ge]; exact Complex.continuous_re.comp (continuous_const.mul cG)
  have sg : HasCompactSupport g := by
    rw [ge]; exact (sG.mul_left (f := fun _ => conj (F a))).comp_left (g := Complex.re) rfl
  have ig : ∫ x, g x = 0 := by
    have i : Integrable fun x => conj (F a) * (F x * ((∏ j, b j (x j) : ℝ) : ℂ)) := (cG.integrable_of_hasCompactSupport sG).const_mul _
    have e := integral_re (𝕜 := ℂ) i
    simp only [pe] at z
    rw [integral_const_mul, z, mul_zero] at e
    rw [ge]; simpa using e
  have a0 : 0 < g a := by
    refine mul_pos (hr a (Metric.mem_ball_self r0)).1 (Finset.prod_pos fun j _ => ?_)
    rw [(b j).one_of_mem_closedBall (Metric.mem_closedBall_self r2.le)]; exact one_pos
  exact absurd ig (integral_pos_of_integrable_nonneg_nonzero cg (cg.integrable_of_hasCompactSupport sg) g0 a0.ne').ne'

theorem word_positive {k : ℕ} (V : Fin k → Label) {f : Fin k → Test} (c : ∀ j, HasCompactSupport (f j))
    (s : (Set.univ.pi fun j => tsupport (f j)) ⊆ later k) (ne : ∀ j, (tsupport (f j)).Nonempty) : Positive (word V f) := by
  choose p hp using ne
  have two (i j : Fin k) (ij : i < j) : ∀ x ∈ tsupport (f i), ∀ y ∈ tsupport (f j), x 0 < y 0 := fun x hx y hy => by
    have m := s (show Function.update (Function.update p i x) j y ∈ _ from fun l _ => by
      by_cases h : l = j
      · subst h; simpa using hy
      · by_cases h' : l = i
        · subst h'; simpa [Function.update_of_ne h] using hx
        · simpa [Function.update_of_ne h, Function.update_of_ne h'] using hp l)
    simpa [Function.update_of_ne ij.ne] using m.1 i j ij
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro q hq
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hq
    exact c j
  · rw [word, List.pairwise_ofFn]
    exact fun i j ij => two i j ij
  · intro q hq x hx
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hq
    have m := s (show Function.update p j x ∈ _ from fun l _ => by
      by_cases h : l = j
      · subst h; simpa using hx
      · simpa [Function.update_of_ne h] using hp l)
    simpa using m.2 j

theorem positive_nil : Positive (Label := Label) [] := by simp [Positive, Ordered]

theorem val_word (S : Schwinger Label) {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) : val S (word V f) = S k V f := by
  have : ∀ (n : ℕ) (h : n = k) (V' : Fin n → Label) (f' : Fin n → Test), (∀ j, V' j = V (Fin.cast h j)) → (∀ j, f' j = f (Fin.cast h j)) →
      S n V' f' = S k V f := by
    rintro n rfl V' f' a b
    rw [show V' = V from funext a, show f' = f from funext b]
  exact this _ (by simp [word]) _ _ (fun j => by simp [word]; rfl) fun j => by simp [word]; rfl

variable {S : Schwinger Label} {G : Points Label} {o : Ops Label} (ax : Axioms S G o) (K : Space S o)

include ax

theorem cls_nil_norm : ‖K.cls []‖ = 1 := by
  have e := K.inner_cls [] [] [] positive_nil positive_nil List.Forall₂.nil
  have v : val S ([] ++ []) = 1 := ax.points.empty _ _
  rw [v, inner_self_eq_norm_sq_to_K] at e
  have : ‖K.cls []‖ ^ 2 = 1 := by
    have := congrArg Complex.re e
    simpa [← Complex.ofReal_pow] using this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this

theorem core_of (hV : VacuumFixed Label) (hE : EnergyPositive Label) (hC : ConeOfHalf) {U : PoincareRep K.H} {Ω : U.smooth}
    {φ : Label →ₗ[ℂ] Test →ₗ[ℂ] Module.End ℂ U.smooth} (a : Acts K U) (q : Quantized K U Ω φ) (l : FieldLaws (raw K U Ω φ)) :
    Core (raw K U Ω φ) where
  vacuum_norm := by rw [q.vacuum]; exact cls_nil_norm ax K
  vacuum_trans x := by
    change U.trans x (Ω : K.H) = Ω
    rw [q.vacuum]; exact hV S G o ax K U a x
  laws := l
  spectrum := hC K.H U (hE S G o ax K U a)

theorem average (hO : OneField Label) {U : PoincareRep K.H} {Ω : U.smooth} {φ : Label →ₗ[ℂ] Test →ₗ[ℂ] Module.End ℂ U.smooth} (a : Acts K U)
    (q : Quantized K U Ω φ) (c : Core (raw K U Ω φ)) {κ : ℝ → Test} (hκ : IsHeat κ)
    {A : ∀ k, (Fin k → Label) → (Fin k → Fin 4 → ℂ) → U.smooth} (hA : PointField (raw K U Ω φ) κ A) :
    ∀ k (V : Fin k → Label), IsAverage K A V := by
  intro k
  induction k with
  | zero =>
    intro V f _
    have v : (volume : Measure (Fin 0 → E4)) = Measure.dirac 0 := Measure.volume_pi_eq_dirac _
    have z (x : Fin 0 → E4) : (A 0 V (euclid x) : K.H) = K.cls [] := by
      rw [← q.vacuum]; exact congrArg Subtype.val (hA.zero V (euclid x))
    simp only [z]
    simp [v, word]
  | succ k ih => exact fun V => hO S G o ax K U Ω φ a q c κ hκ A hA k V (ih _)

omit ax in
theorem tubeContinuation_of_nodes (hκ : ∃ κ, IsHeat κ) (hP : PointVectors) (hB : Boundary) (hV : VacuumFixed Label) (hE : EnergyPositive Label)
    (hC : ConeOfHalf) (hO : OneField Label) : TubeContinuation Label := by
  intro S G o ax K U Ω φ a q l
  obtain ⟨κ, hκ⟩ := hκ
  have c := core_of ax K hV hE hC a q l
  obtain ⟨A, hA, _⟩ := hP _ c κ hκ
  choose W hW hWA hWt using hB _ c κ hκ A hA
  have av := average ax K hO a q c hκ hA
  refine ⟨W, hW, fun k V x hx => ?_⟩
  -- first at positive times
  have p : ∀ x ∈ later k, W k V (euclid x) - G k x V = 0 := by
    have cW : ContinuousOn (fun x => W k V (euclid x)) (later k) :=
      (hW k V).1.continuousOn.comp euclid_continuous.continuousOn fun x hx => euclid_mem' hx.1
    have cG : ContinuousOn (fun x => G k x V) (later k) :=
      (ax.points.smooth k V).continuousOn.mono fun x hx => later_inj hx.1
    refine zero_of_products (later_open k) (cW.sub cG) fun f cf sf => ?_
    by_cases ne : ∀ j, (tsupport (f j)).Nonempty
    swap
    · push Not at ne
      obtain ⟨j, hj⟩ := ne
      have z (x : Fin k → E4) : ∏ j, f j (x j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_notMem_tsupport (by rw [hj]; exact Set.notMem_empty _))
      simp [z]
    have w := word_positive V cf sf ne
    have cK : IsCompact (Set.univ.pi fun j => tsupport (f j)) := isCompact_univ_pi cf
    have cp : Continuous fun x : Fin k → E4 => ∏ j, f j (x j) :=
      continuous_finsetProd _ fun j _ => (f j).continuous.comp (continuous_apply j)
    have zero (x : Fin k → E4) (hx : x ∉ Set.univ.pi fun j => tsupport (f j)) : ∏ j, f j (x j) = 0 := by
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨j, hj⟩ := hx
      exact Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_notMem_tsupport hj)
    have int {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : (Fin k → E4) → E} (hF : ContinuousOn F (later k)) :
        Integrable fun x => (∏ j, f j (x j)) • F x := by
      have s : Function.support (fun x => (∏ j, f j (x j)) • F x) ⊆ Set.univ.pi fun j => tsupport (f j) := fun x hx => by
        by_contra n; exact hx (by simp [zero x n])
      rw [← integrableOn_iff_integrable_of_support_subset s]
      exact (cp.continuousOn.smul (hF.mono sf)).integrableOn_compact cK
    have cA : ContinuousOn (fun x => (A k V (euclid x) : K.H)) (later k) :=
      (hA.cont k V).comp euclid_continuous.continuousOn fun x hx => euclid_memP hx
    have e1 : val S (word V f) = ∫ x, (∏ j, f j (x j)) • W k V (euclid x) := by
      have i := K.inner_cls [] [] (word V f) positive_nil w List.Forall₂.nil
      rw [List.nil_append, av k V f w, ← integral_inner (int cA)] at i
      rw [← i]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Set.univ.pi fun j => tsupport (f j)
      · have h := hWA k V _ (euclid_memP (sf hx))
        simp only [inner_smul_right, smul_eq_mul]
        rw [h]; congr 2; exact q.vacuum.symm
      · simp [zero x hx]
    have tf : TimeOrdered f := ⟨cf, fun i j ij x hx y hy => by
      have h := w.1.2; rw [word, List.pairwise_ofFn] at h; exact h ij x hx y hy⟩
    have e2 : val S (word V f) = ∫ x, (∏ j, f j (x j)) • G k x V := by
      rw [val_word, ax.points.kernel k V f tf]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp [mul_comm])
    have d : (fun x => (W k V (euclid x) - G k x V) * ∏ j, f j (x j)) =
        fun x => (∏ j, f j (x j)) • W k V (euclid x) - (∏ j, f j (x j)) • G k x V := by
      funext x; simp only [smul_eq_mul]; ring
    rw [d, integral_sub (int cW) (int cG), ← e1, ← e2, sub_self]
  -- then at all times, by a translation
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, ∀ j, 0 < x j 0 + σ := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun j => -(x j 0)).bddAbove
    exact ⟨M + 1, fun j => by have := hM ⟨j, rfl⟩; simp only at this; linarith⟩
  have t0 (j : Fin k) : (x j + σ • e0) 0 = x j 0 + σ := by simp [e0]
  have m : (fun j => x j + σ • e0) ∈ later k := ⟨fun i j ij => by simpa [t0] using hx i j ij, fun j => by simpa [t0] using hσ j⟩
  have u : upAll σ (euclid x) = euclid fun j => x j + σ • e0 := by
    funext j μ
    by_cases h : μ = 0
    · subst h; simp [upAll, euclid, e0, add_mul]
    · simp [upAll, euclid, e0, h, PiLp.single_apply]
  rw [← hWt k V _ (euclid_mem' hx) σ, u, sub_eq_zero.mp (p _ m), ax.trans k (σ • e0) x V (later_inj hx)]

omit ax in
/-- The three parts give the node -/
theorem oneFieldNear_of_parts (h1 : NearShift Label) (h2 : NearReal Label) (h3 : NearContinue) : OneFieldNear Label := by
  intro S G o ax K U Ω φ a q c κ hκ A pA k V av F pF f pf τ t0 ht
  obtain ⟨Fτ, L, m, pL, mL, δ, d0, w, wc, wd, wr, wi⟩ := h1 S G o ax K U Ω φ q k V F pF f pf τ t0 ht
  have tord : TimeOrdered f := by
    have := pf.1
    refine ⟨fun j => this.1 (V j.succ, f j) (by simpa [word, List.mem_ofFn] using ⟨j, rfl, rfl⟩), fun i j ij => ?_⟩
    exact List.pairwise_ofFn.mp this.2 ij
  obtain ⟨δ', d1, dd, e⟩ := h3 k (fun z => ⟪K.cls F, (A (k + 1) V z : K.H)⟫_ℂ) (continuousOn_const.inner (pA.cont (k + 1) V))
    (pA.hol (k + 1) V (K.cls F)) f tord τ t0 ht δ d0 w wc wd fun h ch => by
      rw [← wr h ch ⟨K.cls L, q.smooth L pL⟩ rfl]
      exact h2 S G o ax K U Ω φ a q c κ hκ A pA k V av F Fτ L pF pL f pf τ t0 m mL h ch _ rfl
  exact ⟨δ', d1, fun h ch s => ⟨(wi h ch fun x hx => (s x hx).trans_le dd).1, by
    rw [(wi h ch fun x hx => (s x hx).trans_le dd).2]; exact e h ch s⟩⟩

omit ax in
/-- Bounded words give positive energy. -/
theorem energyPositive_of_parts (h1 : WordBounded Label) (h2 : HalfSpectrum) : EnergyPositive Label := by
  intro S G o ax K U a f hf v
  let W := Band.smear U f
  have z : ∀ x ∈ Submodule.span ℂ (K.cls '' {F | Positive F}), Band.smear U f x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]
    | mem x hx =>
      obtain ⟨F, pF, rfl⟩ := hx
      let Ft : ℝ → Wd Label := fun t => F.map fun p => (p.1, SchwartzMap.compSubConstCLM ℂ (t • e0) p.2)
      have mF : ∀ t ≥ 0, Moved (t • e0) F (Ft t) := fun t _ => by
        rw [Moved, List.forall₂_map_right_iff]
        exact List.forall₂_same.2 fun p _ => ⟨rfl, fun x => by simp⟩
      obtain ⟨u, uc, ud, ur, ui⟩ := a.time F Ft pF mF
      obtain ⟨C, hC⟩ := h1 S G o ax K F Ft pF mF
      exact h2 K.H U (K.cls F) u uc ud ur ⟨C, fun t ht => by rw [ui t ht]; exact hC t ht⟩ f hf
  exact congrFun (Continuous.ext_on K.dense (Band.smear U f).continuous continuous_const z) v

end Recon
