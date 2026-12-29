import GoT.Compat
import GoT.Lib.Band
import GoT.Lib.Smear
import GoT.Lib.Move
import GoT.Stmt.SymbolBound

/-!
# Energy cutoffs, and smears acting on smooth vectors

`cut n` is a sequence of energy cutoffs that converges strongly to one; smears commute with `P`.
From the proof of `EnergyDense`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace GoT.FourierTransform
open Complex Matrix Filter Topology MeasureTheory

namespace GoT.Energy

open PoincareRep Band

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : PoincareRep H)

theorem gen_hasFDerivAt (v : U.smooth) :
    HasFDerivAt (fun x => U.trans x (v : H)) (fderiv ℝ (fun x => U.trans x (v : H)) 0) 0 :=
  ((ContDiff.differentiable (show ContDiff ℝ ∞ fun x => U.trans x (v : H) from v.2)
    (by simp)).differentiableAt (x := (0 : E4))).hasFDerivAt

/-- Generators are antisymmetric. -/
theorem gen_inner (e : E4) (v w : U.smooth) :
    ⟪(w : H), (U.gen e v : H)⟫_ℂ = -⟪(U.gen e w : H), (v : H)⟫_ℂ := by
  have line (u : U.smooth) (s : ℝ) :
      HasDerivAt (fun t : ℝ => U.trans ((s * t) • e) (u : H)) (s • (U.gen e u : H)) 0 := by
    have l : HasDerivAt (fun t : ℝ => (s * t) • e) (s • e) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul s).smul_const e
    have g := gen_hasFDerivAt U u
    rw [show (0 : E4) = (s * (0 : ℝ)) • e by simp] at g
    have k := g.comp_hasDerivAt (0 : ℝ) l
    rw [show (s * (0 : ℝ)) • e = (0 : E4) by simp, map_smul] at k
    exact k
  have a := (hasDerivAt_const (0 : ℝ) (w : H)).inner ℂ (line v 1)
  have b := (line w (-1)).inner ℂ (hasDerivAt_const (0 : ℝ) (v : H))
  have q : (fun t : ℝ => ⟪(w : H), U.trans ((1 * t) • e) (v : H)⟫_ℂ) =
      fun t : ℝ => ⟪U.trans ((-1 * t) • e) (w : H), (v : H)⟫_ℂ := by
    funext t
    rw [Move.inner_trans]
    simp
  rw [q] at a
  have r := a.unique b
  simpa using r

theorem P_symm (μ : Fin 4) (v w : U.smooth) :
    ⟪(w : H), (U.P μ v : H)⟫_ℂ = ⟪(U.P μ w : H), (v : H)⟫_ℂ := by
  simp only [P, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right, inner_smul_left,
    gen_inner U _ v w]
  split_ifs <;> simp

variable [CompleteSpace H]

/-- A smear as a map of smooth vectors. -/
def act (f : Test) (v : U.smooth) : U.smooth := ⟨smear U f v, smear_mem_smooth U f v⟩

theorem P_act (μ : Fin 4) (f : Test) (v : U.smooth) : U.P μ (act U f v) = act U f (U.P μ v) := by
  have g (e : E4) : (U.gen e (act U f v) : H) = smear U f (U.gen e v) := by
    have a := ((smear U f).restrictScalars ℝ).hasFDerivAt.comp (0 : E4) (gen_hasFDerivAt U v)
    have b := gen_hasFDerivAt U (act U f v)
    have q : (fun x => U.trans x (act U f v : H)) = fun x => smear U f (U.trans x (v : H)) :=
      funext fun x => (smear_trans U f v x).symm
    rw [q] at b
    have c := b.unique a
    change fderiv ℝ (fun x => U.trans x (act U f v : H)) 0 e = _
    rw [q]
    exact congrArg (fun T : E4 →L[ℝ] H => T e) c
  refine Subtype.ext ?_
  change _ • (U.gen _ (act U f v) : H) = smear U f (_ • (U.gen _ v : H))
  rw [g, map_smul]

theorem act_add (f : Test) (v w : U.smooth) : act U f (v + w) = act U f v + act U f w :=
  Subtype.ext (by simp [act])

theorem energy_act (k : ℕ) (f : Test) (v : U.smooth) :
    U.energy k (act U f v) = act U f (U.energy k v) := by
  induction k with
  | zero => simp [energy]
  | succ k ih =>
    have e (w : U.smooth) : U.energy (k + 1) w = U.energy k w + U.P 0 (U.energy k w) := by
      simp only [energy, pow_succ', Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply]
    rw [e, e, ih, P_act, act_add]

/-- A smear with real symbol is symmetric. -/
theorem smear_symm (f : Test) (h : ∀ p, ∃ r : ℝ, symbol f p = r) (v w : H) :
    ⟪smear U f v, w⟫_ℂ = ⟪v, smear U f w⟫_ℂ := by
  have k := Smear.fn_adjoint U (𝓕 f) (𝓕 f) (fun p => by
    obtain ⟨r, hr⟩ := h (Band.freq.symm p)
    rw [symbol_eq_fourier, ContinuousLinearEquiv.apply_symm_apply] at hr
    rw [hr, conj_ofReal]) v w
  rwa [Smear.fn_symbol, Smear.fn_symbol] at k

/-- A smear whose symbol is supported below `E` maps into the band. -/
theorem smear_mem_low_of (f : Test) {E : ℝ} (h : tsupport (symbol f) ⊆ {p | p 0 < E}) (v : H) :
    smear U f v ∈ U.low E := by
  refine (mem_low U).mpr fun g hg => ?_
  rw [← smear_conv]
  have z : conv g f = 0 := by
    refine symbol_inj (funext fun p => ?_)
    have s0 : symbol (0 : Test) p = 0 := by simp [symbol]
    rw [symbol_conv, s0]
    by_cases hp : symbol f p = 0
    · rw [hp, mul_zero]
    · have a : p 0 < E := h (subset_tsupport _ hp)
      have b : symbol g p = 0 := by
        by_contra n
        exact Set.disjoint_left.mp hg (subset_tsupport _ n) a.le
      rw [b, zero_mul]
  rw [z]
  simp [smear_apply]

/-- The energy cutoff at `n`. -/
def cut (n : ℕ) : Test := (exists_low_cutoff (lt_add_one (n : ℝ))).choose

theorem cut_supp (n : ℕ) : tsupport (symbol (cut n)) ⊆ {p | p 0 < (n : ℝ) + 1} :=
  (exists_low_cutoff (lt_add_one (n : ℝ))).choose_spec.2.1

theorem cut_one (n : ℕ) : ∀ᶠ p in 𝓝ˢ (forwardCone ∩ {p | p 0 ≤ (n : ℝ)}), symbol (cut n) p = 1 :=
  (exists_low_cutoff (lt_add_one (n : ℝ))).choose_spec.2.2.1

theorem cut_range (n : ℕ) (p : E4) : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ symbol (cut n) p = r :=
  (exists_low_cutoff (lt_add_one (n : ℝ))).choose_spec.2.2.2 p

theorem cut_low (n : ℕ) (v : H) : smear U (cut n) v ∈ U.low ((n : ℝ) + 1) :=
  smear_mem_low_of U _ (cut_supp n) v

variable (bound : Stmt.SymbolBound) (sp : U.SpectrumIn forwardCone)

include bound sp in
theorem cut_norm (n : ℕ) (v : H) : ‖smear U (cut n) v‖ ≤ ‖v‖ := by
  have := bound H U forwardCone isClosed_forwardCone sp (cut n) 1 (fun p _ => by
    obtain ⟨r, r0, r1, e⟩ := cut_range n p
    rw [e, norm_real, Real.norm_eq_abs, abs_of_nonneg r0]; exact r1) v
  simpa [smear_apply] using this

include bound sp in
/-- On smeared vectors the cutoffs converge, because symbols decay. -/
theorem cut_smear (f : Test) (v : H) :
    Tendsto (fun n => smear U f v - smear U (cut n) (smear U f v)) atTop (𝓝 0) := by
  obtain ⟨C, C0, hC⟩ := (sym f).decay 1 0
  have b (n : ℕ) (hn : 0 < n) :
      ‖smear U f v - smear U (cut n) (smear U f v)‖ ≤ C * ‖v‖ / n := by
    have n0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← smear_conv, ← smear_sub, mul_div_right_comm]
    refine bound H U forwardCone isClosed_forwardCone sp _ _ (fun p hp => ?_) v
    obtain ⟨r, r0, r1, e⟩ := cut_range n p
    have h : symbol (f - conv (cut n) f) p = ((1 - r : ℝ) : ℂ) * symbol f p := by
      rw [symbol_sub, symbol_conv, e]; push_cast; ring
    rcases le_or_gt (p 0) n with h0 | h0
    · have : symbol (cut n) p = 1 :=
        (eventually_nhdsSet_iff_forall.mp (cut_one n) p ⟨hp, h0⟩).self_of_nhds
      rw [symbol_sub, symbol_conv, this, one_mul, sub_self, norm_zero]
      positivity
    · have d := hC p
      rw [norm_iteratedFDeriv_zero, coe_sym, pow_one] at d
      have pn : (n : ℝ) ≤ ‖p‖ := h0.le.trans ((le_abs_self _).trans (by
        simpa using PiLp.norm_apply_le p 0))
      rw [h, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith), le_div_iff₀ n0]
      have := norm_nonneg (symbol f p)
      calc (1 - r) * ‖symbol f p‖ * n ≤ 1 * ‖symbol f p‖ * ‖p‖ := by
            gcongr
            linarith
        _ ≤ C := by linarith
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (C * ‖v‖))
  filter_upwards [eventually_gt_atTop 0] with n hn using b n hn

include bound sp in
/-- Smeared vectors span a dense subspace. -/
theorem dense_smear : Dense (Submodule.span ℂ {w : H | ∃ f v, w = smear U f v} : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro w hw
  have z (n : ℕ) : smear U (cut n) w = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), ← smear_symm U (cut n) fun p =>
      (cut_range n p).imp fun _ h => h.2.2]
    exact (Submodule.mem_orthogonal _ _).mp hw _ (Submodule.subset_span ⟨_, _, rfl⟩)
  refine eq_zero_of_smear U fun f => ?_
  have t := cut_smear U bound sp f w
  simp only [smear_comm U (cut _) f, z, map_zero, sub_zero] at t
  exact tendsto_nhds_unique tendsto_const_nhds t

include bound sp in
/-- Energy cutoffs converge strongly to one. -/
theorem cut_tendsto (v : H) : Tendsto (fun n => smear U (cut n) v) atTop (𝓝 v) := by
  have d (w : H) (hw : w ∈ Submodule.span ℂ {w : H | ∃ f v, w = smear U f v}) :
      Tendsto (fun n => smear U (cut n) w) atTop (𝓝 w) := by
    induction hw using Submodule.span_induction with
    | mem w h =>
      obtain ⟨f, u, rfl⟩ := h
      simpa using (cut_smear U bound sp f u).const_sub (smear U f u)
    | zero => simp
    | add a b _ _ ha hb => simpa using ha.add hb
    | smul c a _ ha => simpa using ha.const_smul c
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨w, hw, h⟩ := Metric.dense_iff.mp (dense_smear U bound sp) v (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (d w h) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have a := cut_norm U bound sp n (v - w)
  rw [map_sub, ← dist_eq_norm, ← dist_eq_norm, dist_comm v w] at a
  have b := hN n hn
  have c := Metric.mem_ball.mp hw
  linarith [dist_triangle4 (smear U (cut n) v) (smear U (cut n) w) w v]

include bound sp in
/-- `H ≥ a` on the vectors killed by a cutoff that is one below `a`. -/
theorem lower_low {N : ℕ} {a : ℝ} (a0 : 0 ≤ a) (u : U.smooth) (hu : (u : H) ∈ U.low N) (g : Test)
    (hg : smear U g u = 0) (gr : ∀ p, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ symbol g p = r)
    (g1 : ∀ p ∈ forwardCone, p 0 < a → symbol g p = 1) :
    a * ‖(u : H)‖ ^ 2 ≤ (⟪(u : H), (U.P 0 u : H)⟫_ℂ).re := by
  let f : Test := cut N - conv (cut N) g
  have hf (p : E4) : symbol f p = (1 - symbol g p) * symbol (cut N) p := by
    simp only [f, symbol_sub, symbol_conv]; ring
  have fu : (u : H) = smear U f u := by
    rw [smear_sub, smear_conv, hg, map_zero, sub_zero]
    exact (smear_low_eq_self U isClosed_forwardCone subset_rfl sp hu _ (cut_one N)).symm
  have key (R : ℝ) (h1 : N + 1 ≤ R) (h2 : a ≤ R) :
      ‖(R : ℂ) • (u : H) - (U.P 0 u : H)‖ ≤ (R - a) * ‖(u : H)‖ := by
    have e : (R : ℂ) • (u : H) - (U.P 0 u : H) = smear U ((R : ℂ) • f - mom 0 f) u := by
      rw [smear_sub, smear_smul, ← fu, ← P_smear U 0 f u u fu]
    rw [e]
    refine bound H U forwardCone isClosed_forwardCone sp _ _ (fun p hp => ?_) _
    have s : symbol ((R : ℂ) • f - mom 0 f) p = ((R - p 0 : ℝ) : ℂ) * symbol f p := by
      have : symbol ((R : ℂ) • f) p = R * symbol f p := by
        simp only [symbol, GoT.smul_apply, smul_eq_mul, mul_assoc]
        exact integral_const_mul _ _
      rw [symbol_sub, this, symbol_mom]; push_cast; ring
    obtain ⟨r, r0, r1, er⟩ := gr p
    obtain ⟨t, t0, t1, et⟩ := cut_range N p
    by_cases h0 : symbol f p = 0
    · rw [s, h0, mul_zero, norm_zero]; linarith
    rw [hf] at h0
    have p1 : a ≤ p 0 := by
      by_contra n
      exact h0 (by rw [g1 p hp (not_le.mp n)]; simp)
    have p2 : p 0 < N + 1 := cut_supp N (subset_tsupport _ (right_ne_zero_of_mul h0))
    rw [s, hf, er, et]
    have : ((R - p 0 : ℝ) : ℂ) * ((1 - (r : ℂ)) * t) = (((R - p 0) * ((1 - r) * t) : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, norm_real, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (by linarith) (mul_nonneg (by linarith) t0))]
    have q : (1 - r) * t ≤ 1 := by nlinarith
    have q0 : 0 ≤ (1 - r) * t := mul_nonneg (by linarith) t0
    nlinarith
  set b := (⟪(u : H), (U.P 0 u : H)⟫_ℂ).re with hb
  have sq (R : ℝ) (h1 : N + 1 ≤ R) (h2 : a ≤ R) :
      2 * R * (a * ‖(u : H)‖ ^ 2 - b) ≤ a ^ 2 * ‖(u : H)‖ ^ 2 := by
    have k := pow_le_pow_left₀ (norm_nonneg _) (key R h1 h2) 2
    have x := @norm_sub_sq ℂ H _ _ _ ((R : ℂ) • (u : H)) (U.P 0 u : H)
    rw [inner_smul_left, conj_ofReal, RCLike.re_eq_complex_re, re_ofReal_mul, ← hb, norm_smul,
      norm_real, mul_pow, Real.norm_eq_abs, sq_abs] at x
    rw [x] at k
    nlinarith [sq_nonneg ‖(U.P 0 u : H)‖]
  by_contra n
  have d : 0 < a * ‖(u : H)‖ ^ 2 - b := by linarith [not_le.mp n]
  set c := a * ‖(u : H)‖ ^ 2 - b
  have m : 0 ≤ a ^ 2 * ‖(u : H)‖ ^ 2 / c := by positivity
  have N0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have := sq (N + 1 + a + a ^ 2 * ‖(u : H)‖ ^ 2 / c) (by linarith) (by linarith)
  have z : a ^ 2 * ‖(u : H)‖ ^ 2 / c * c = a ^ 2 * ‖(u : H)‖ ^ 2 := div_mul_cancel₀ _ d.ne'
  nlinarith [mul_nonneg N0 d.le, mul_nonneg a0 d.le, mul_nonneg m d.le]

include bound sp in
theorem lower {a : ℝ} (a0 : 0 ≤ a) (v : U.smooth) (g : Test)
    (hg : smear U g v = 0) (gr : ∀ p, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ symbol g p = r)
    (g1 : ∀ p ∈ forwardCone, p 0 < a → symbol g p = 1) :
    a * ‖(v : H)‖ ^ 2 ≤ (⟪(v : H), (U.P 0 v : H)⟫_ℂ).re := by
  have t1 := cut_tendsto U bound sp (v : H)
  have t2 := cut_tendsto U bound sp (U.P 0 v : H)
  refine le_of_tendsto_of_tendsto' ((t1.norm.pow 2).const_mul a)
    ((continuous_re.tendsto _).comp (t1.inner t2)) fun n => ?_
  have k := lower_low U bound sp (N := n + 1) a0 (act U (cut n) v)
    (by push_cast; exact cut_low U n v) g
    (by change smear U g (smear U (cut n) v) = 0; rw [smear_comm, hg, map_zero]) gr g1
  rw [P_act] at k
  exact k

end GoT.Energy
