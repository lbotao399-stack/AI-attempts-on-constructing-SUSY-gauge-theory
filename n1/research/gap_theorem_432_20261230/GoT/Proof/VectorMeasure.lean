import GoT.Lib.Energy
import GoT.Lib.Lorentz
import GoT.Stmt.VectorMeasure

/-!
# The spectral measure of a vector

`s ↦ ⟪v, s(H, P) v⟫` is a functional on real Schwartz symbols, bounded by the supremum over the cone and
positive on squares. Hahn-Banach and Riesz-Markov-Kakutani make it a measure (`exists_measure`), and
Fubini turns the identity for symbols into the one for characters.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace BoundedContinuousFunction
  CompactlySupported

open Complex Matrix Filter Topology MeasureTheory

namespace GoT.VectorMeasure

/-- A real function with compact support is a uniform limit of smooth ones. -/
theorem exists_near {g : E4 → ℝ} (c : Continuous g) (k : HasCompactSupport g) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : 𝓢(E4, ℝ), HasCompactSupport s ∧ ∀ p, |s p - g p| < ε := by
  obtain ⟨h, sm, near, supp⟩ := c.exists_contDiff_approx ⊤ (continuous_const (y := ε)) fun _ => hε
  have k' : HasCompactSupport h := k.mono supp
  exact ⟨k'.toSchwartzMap sm, k', fun p => by simpa [Real.dist_eq] using near p⟩

/-- A real smooth cutoff. -/
theorem exists_bump {K W : Set E4} (hK : IsCompact K) (hW : IsOpen W) (h : K ⊆ W) :
    ∃ s : 𝓢(E4, ℝ), HasCompactSupport s ∧ tsupport s ⊆ W ∧ (∀ p ∈ K, s p = 1) ∧
      ∀ p, 0 ≤ s p ∧ s p ≤ 1 := by
  obtain ⟨χ, cs, ts, one, r⟩ := Band.exists_cutoff hK hW h
  have sub : Function.support (SchwartzMap.postcompCLM reCLM χ) ⊆ Function.support χ :=
    fun p hp h0 => hp (by simp [h0])
  refine ⟨SchwartzMap.postcompCLM reCLM χ, cs.mono sub, (closure_mono sub).trans ts,
    fun p hp => ?_, fun p => ?_⟩
  · simp [(eventually_nhdsSet_iff_forall.mp one p hp).self_of_nhds]
  · obtain ⟨t, t0, t1, e⟩ := r p
    simp [e, t0, t1]

/-- A bounded functional on bounded continuous functions that is positive on squares of real Schwartz
functions is positive on nonnegative functions of compact support. -/
theorem nonneg_of_sq (Λ : (E4 →ᵇ ℝ) →L[ℝ] ℝ) {C : ℝ} (C0 : 0 ≤ C) (bΛ : ∀ g : E4 →ᵇ ℝ, |Λ g| ≤ C * ‖g‖)
    (sq : ∀ s k : 𝓢(E4, ℝ), (∀ p, k p = s p * s p) → 0 ≤ Λ k.toBoundedContinuousFunction)
    (g : C_c(E4, ℝ)) (hg : 0 ≤ g) : 0 ≤ Λ (g : E4 →ᵇ ℝ) := by
  have g0 (p) : 0 ≤ g p := hg p
  obtain ⟨M, M0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ p, √(g p) ≤ M :=
    ⟨√‖(g : E4 →ᵇ ℝ)‖, Real.sqrt_nonneg _, fun p => Real.sqrt_le_sqrt
      ((le_abs_self _).trans ((g : E4 →ᵇ ℝ).norm_coe_le_norm p))⟩
  have key (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) : -(C * (2 * M + 1)) * ε ≤ Λ (g : E4 →ᵇ ℝ) := by
    have cs : HasCompactSupport fun p => √(g p) :=
      g.hasCompactSupport.mono fun p hp h => hp (by simp [show g p = 0 from h])
    obtain ⟨s, -, near⟩ := exists_near (g := fun p => √(g p)) (Real.continuous_sqrt.comp g.continuous) cs h0
    let k : 𝓢(E4, ℝ) := SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) s s
    have hk (p) : k p = s p * s p := by simp [k]
    have d : ‖(g : E4 →ᵇ ℝ) - k.toBoundedContinuousFunction‖ ≤ (2 * M + 1) * ε := by
      refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p => ?_
      have q := Real.mul_self_sqrt (g0 p)
      have n := near p
      have : g p - k p = -((s p - √(g p)) * (s p - √(g p) + 2 * √(g p))) := by
        rw [hk]; linear_combination -q
      change |g p - k p| ≤ _
      rw [this, abs_neg, abs_mul, mul_comm]
      have a : |s p - √(g p) + 2 * √(g p)| ≤ 2 * M + 1 := by
        have := hM p
        have := Real.sqrt_nonneg (g p)
        rw [abs_lt] at n
        rw [abs_le]; constructor <;> linarith
      gcongr
    have a := sq s k hk
    have b := bΛ ((g : E4 →ᵇ ℝ) - k.toBoundedContinuousFunction)
    rw [map_sub] at b
    have c := neg_le_of_abs_le (b.trans (mul_le_mul_of_nonneg_left d C0))
    linarith
  by_contra n
  have n := not_le.mp n
  have D0 : 0 ≤ C * (2 * M + 1) := by positivity
  set D := C * (2 * M + 1)
  set y := Λ (g : E4 →ᵇ ℝ)
  have z := key (min 1 (-y / (2 * (D + 1)))) (lt_min one_pos (div_pos (by linarith) (by linarith)))
    (min_le_left _ _)
  have w := mul_le_mul_of_nonneg_left (min_le_right 1 (-y / (2 * (D + 1)))) D0
  have u : D * (-y / (2 * (D + 1))) ≤ -y / 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  linarith

/-- A functional on real Schwartz functions, bounded for the supremum, positive on squares, that
only sees the values on `S`, is a finite measure on `S`. -/
theorem exists_measure (ℓ : 𝓢(E4, ℝ) →ₗ[ℝ] ℝ) {C : ℝ} (C0 : 0 ≤ C)
    (bd : ∀ s : 𝓢(E4, ℝ), |ℓ s| ≤ C * ‖s.toBoundedContinuousFunction‖)
    (sq : ∀ s k : 𝓢(E4, ℝ), (∀ p, k p = s p * s p) → 0 ≤ ℓ k)
    {S : Set E4} (cS : IsClosed S) (van : ∀ s : 𝓢(E4, ℝ), (∀ p ∈ S, s p = 0) → ℓ s = 0) :
    ∃ μ : Measure E4, IsFiniteMeasure μ ∧ μ Sᶜ = 0 ∧ ∀ s : 𝓢(E4, ℝ), ∫ p, s p ∂μ = ℓ s := by
  let j : 𝓢(E4, ℝ) →ₗ[ℝ] E4 →ᵇ ℝ :=
    (SchwartzMap.toBoundedContinuousFunctionCLM ℝ E4 ℝ).toLinearMap
  have ij : Function.Injective j := SchwartzMap.toBoundedContinuousFunctionCLM_injective ℝ E4 ℝ
  let R : Subspace ℝ (E4 →ᵇ ℝ) := LinearMap.range j
  let e : 𝓢(E4, ℝ) ≃ₗ[ℝ] R := LinearEquiv.ofInjective j ij
  let ℓ₀ : R →ₗ[ℝ] ℝ := ℓ ∘ₗ e.symm.toLinearMap
  have q (s : 𝓢(E4, ℝ)) : ℓ₀ (e s) = ℓ s := by simp [ℓ₀]
  have bq (x : R) : ‖ℓ₀ x‖ ≤ C * ‖x‖ := by
    obtain ⟨s, rfl⟩ := e.surjective x
    exact (congrArg _ (q s)).trans_le (bd s)
  let ℓ' : StrongDual ℝ R := LinearMap.mkContinuous (E := R) ℓ₀ C bq
  obtain ⟨Λ, hΛ, nΛ⟩ := exists_extension_norm_eq R ℓ'
  have ext (s : 𝓢(E4, ℝ)) : Λ s.toBoundedContinuousFunction = ℓ s := by
    exact (hΛ (e s)).trans (q s)
  have bΛ (g : E4 →ᵇ ℝ) : |Λ g| ≤ C * ‖g‖ := by
    refine (Λ.le_opNorm g).trans ?_
    rw [nΛ]
    gcongr
    exact LinearMap.mkContinuous_norm_le _ C0 _
  -- positivity
  have pos (g : C_c(E4, ℝ)) (hg : 0 ≤ g) : 0 ≤ Λ (g : E4 →ᵇ ℝ) := by
    have g0 (p) : 0 ≤ g p := hg p
    obtain ⟨M, M0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ p, √(g p) ≤ M :=
      ⟨√‖(g : E4 →ᵇ ℝ)‖, Real.sqrt_nonneg _, fun p => Real.sqrt_le_sqrt
        ((le_abs_self _).trans ((g : E4 →ᵇ ℝ).norm_coe_le_norm p))⟩
    have key (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) : -(C * (2 * M + 1)) * ε ≤ Λ (g : E4 →ᵇ ℝ) := by
      obtain ⟨s, -, near⟩ := exists_near (g := fun p => √(g p)) (Real.continuous_sqrt.comp g.continuous)
        (g.hasCompactSupport.comp_left Real.sqrt_zero) h0
      let k : 𝓢(E4, ℝ) := SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) s s
      have hk (p) : k p = s p * s p := by simp [k]
      have d : ‖(g : E4 →ᵇ ℝ) - k.toBoundedContinuousFunction‖ ≤ (2 * M + 1) * ε := by
        refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p => ?_
        have q := Real.mul_self_sqrt (g0 p)
        have n := near p
        have : g p - k p = -((s p - √(g p)) * (s p - √(g p) + 2 * √(g p))) := by
          rw [hk]; linear_combination -q
        change |g p - k p| ≤ _
        rw [this, abs_neg, abs_mul, mul_comm]
        have a : |s p - √(g p) + 2 * √(g p)| ≤ 2 * M + 1 := by
          have := hM p
          have := Real.sqrt_nonneg (g p)
          rw [abs_lt] at n
          rw [abs_le]; constructor <;> linarith
        gcongr
      have a := sq s k hk
      rw [← ext] at a
      have b := bΛ ((g : E4 →ᵇ ℝ) - k.toBoundedContinuousFunction)
      rw [map_sub] at b
      have c := neg_le_of_abs_le (b.trans (mul_le_mul_of_nonneg_left d C0))
      linarith
    by_contra n
    have n := not_le.mp n
    have D0 : 0 ≤ C * (2 * M + 1) := by positivity
    set D := C * (2 * M + 1)
    set y := Λ (g : E4 →ᵇ ℝ)
    have z := key (min 1 (-y / (2 * (D + 1)))) (lt_min one_pos (div_pos (by linarith) (by linarith)))
      (min_le_left _ _)
    have w := mul_le_mul_of_nonneg_left (min_le_right 1 (-y / (2 * (D + 1)))) D0
    have u : D * (-y / (2 * (D + 1))) ≤ -y / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    linarith
  let Φ : C_c(E4, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := fun g => Λ (g : E4 →ᵇ ℝ)
      map_add' := fun g h => by rw [← map_add]; rfl
      map_smul' := fun c g => by rw [RingHom.id_apply, ← map_smul]; rfl } pos
  have hΦ (s : 𝓢(E4, ℝ)) (k : HasCompactSupport s) : Φ ⟨⟨s, s.continuous⟩, k⟩ = ℓ s := by
    rw [← ext]; rfl
  let μ := RealRMK.rieszMeasure Φ
  have compact_le (K : Set E4) (hK : IsCompact K) (s : 𝓢(E4, ℝ)) (cs : HasCompactSupport s)
      (one : ∀ p ∈ K, s p = 1) (r : ∀ p, 0 ≤ s p) : μ K ≤ ENNReal.ofReal (ℓ s) := by
    rw [← hΦ s cs]
    exact RealRMK.rieszMeasure_le_of_eq_one Φ (f := ⟨⟨s, s.continuous⟩, cs⟩) r hK one
  have reg : μ.Regular := by unfold μ; infer_instance
  have fin : IsFiniteMeasure μ := by
    refine ⟨lt_of_le_of_lt (b := ENNReal.ofReal C) ?_ ENNReal.ofReal_lt_top⟩
    rw [isOpen_univ.measure_eq_iSup_isCompact]
    refine iSup₂_le fun K _ => iSup_le fun hK => ?_
    obtain ⟨s, cs, -, one, r⟩ := exists_bump hK isOpen_univ (Set.subset_univ K)
    refine (compact_le K hK s cs one fun p => (r p).1).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (le_abs_self _).trans ((bd s).trans (mul_le_of_le_one_right C0 ?_))
    refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun p => ?_
    exact abs_le.mpr ⟨by linarith [(r p).1, show s.toBoundedContinuousFunction p = s p from rfl], (r p).2⟩
  refine ⟨μ, fin, ?_, fun s => ?_⟩
  · rw [cS.isOpen_compl.measure_eq_iSup_isCompact, ← nonpos_iff_eq_zero]
    refine iSup₂_le fun K sK => iSup_le fun hK => ?_
    obtain ⟨s, cs, ts, one, r⟩ := exists_bump hK cS.isOpen_compl sK
    refine (compact_le K hK s cs one fun p => (r p).1).trans ?_
    rw [van s fun p hp => ?_, ENNReal.ofReal_zero]
    by_contra n
    exact ts (subset_tsupport _ n) hp
  · -- Schwartz functions are uniform limits of compactly supported ones
    let m := μ.real Set.univ
    have key (ε : ℝ) (h0 : 0 < ε) : |∫ p, s p ∂μ - ℓ s| ≤ (m + C) * ε := by
      obtain ⟨K, hK, far⟩ : ∃ K : Set E4, IsCompact K ∧ ∀ p ∉ K, |s p| ≤ ε := by
        have t := s.toZeroAtInfty.zero_at_infty'.eventually (Metric.closedBall_mem_nhds 0 h0)
        obtain ⟨K, hK, sub⟩ := mem_cocompact.mp t
        exact ⟨K, hK, fun p hp => by simpa using sub hp⟩
      obtain ⟨χ, cs, -, one, r⟩ := exists_bump hK isOpen_univ (Set.subset_univ K)
      let k : 𝓢(E4, ℝ) := SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) χ s
      have hk (p) : k p = χ p * s p := by simp [k]
      have ck : HasCompactSupport k := cs.mono fun p hp h0 => hp (by
        change χ p = 0 at h0
        rw [hk, h0, zero_mul])
      have near (p) : |s p - k p| ≤ ε := by
        rw [hk]
        by_cases hp : p ∈ K
        · simp [one p hp, h0.le]
        · have : s p - χ p * s p = (1 - χ p) * s p := by ring
          rw [this, abs_mul, abs_of_nonneg (by linarith [(r p).2])]
          have := far p hp
          nlinarith [(r p).1, (r p).2, abs_nonneg (s p)]
      have ik : ∫ p, k p ∂μ = ℓ k := by
        rw [← hΦ k ck]
        exact RealRMK.integral_rieszMeasure Φ ⟨⟨k, k.continuous⟩, ck⟩
      have int (f : 𝓢(E4, ℝ)) : Integrable f μ :=
        f.toBoundedContinuousFunction.integrable μ
      have a : |∫ p, s p ∂μ - ℓ k| ≤ ε * m := by
        rw [← ik, ← integral_sub (int s) (int k)]
        exact norm_integral_le_of_norm_le_const (f := fun p => s p - k p) (Eventually.of_forall near)
      have b : |ℓ k - ℓ s| ≤ C * ε := by
        rw [abs_sub_comm, ← map_sub]
        refine (bd _).trans (mul_le_mul_of_nonneg_left ?_ C0)
        exact (BoundedContinuousFunction.norm_le h0.le).mpr near
      calc _ ≤ |∫ p, s p ∂μ - ℓ k| + |ℓ k - ℓ s| := abs_sub_le _ _ _
        _ ≤ _ := by linarith
    have D0 : 0 ≤ m + C := add_nonneg measureReal_nonneg C0
    refine sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_))
    refine (key (ε / (m + C + 1)) (by positivity)).trans ?_
    rw [zero_add, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith

theorem character_eq (x p : E4) : character x p = cexp (I * (Lorentz.mdot x p : ℂ)) := rfl

theorem mdot_continuous : Continuous fun q : E4 × E4 => Lorentz.mdot q.1 q.2 := by
  have co (i : Fin 4) : Continuous fun p : E4 => p i := by fun_prop
  exact (((co 0).comp continuous_fst).mul ((co 0).comp continuous_snd)).sub
    (continuous_finsetSum _ fun k _ => ((co _).comp continuous_fst).mul ((co _).comp continuous_snd))

theorem character_continuous : Continuous fun q : E4 × E4 => character q.1 q.2 := by
  simp only [character_eq]
  have := mdot_continuous
  fun_prop

theorem norm_character (x p : E4) : ‖character x p‖ = 1 := by
  rw [character_eq, mul_comm, norm_exp_ofReal_mul_I]

/-- The characteristic function of a finite measure is continuous. -/
theorem continuous_character_integral (μ : Measure E4) [IsFiniteMeasure μ] :
    Continuous fun x => ∫ p, character x p ∂μ := by
  have l (x : E4) : Continuous fun p : E4 => character x p :=
    Continuous.comp (g := fun q : E4 × E4 => character q.1 q.2) (f := fun p : E4 => (x, p))
      character_continuous (continuous_const.prodMk continuous_id)
  have r (p : E4) : Continuous fun x : E4 => character x p :=
    Continuous.comp (g := fun q : E4 × E4 => character q.1 q.2) (f := fun x : E4 => (x, p))
      character_continuous (continuous_id.prodMk continuous_const)
  exact continuous_of_dominated (bound := fun _ => 1) (fun x => (l x).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun p => (norm_character x p).le) (integrable_const _)
    (Eventually.of_forall r)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)

/-- A real symbol as a test function. -/
def lift (s : 𝓢(E4, ℝ)) : Test := Lorentz.inv (SchwartzMap.postcompCLM ofRealCLM s)

theorem symbol_lift (s : 𝓢(E4, ℝ)) (p : E4) : PoincareRep.symbol (lift s) p = (s p : ℂ) := by
  rw [lift, Lorentz.symbol_inv]; simp

theorem lift_add (s t : 𝓢(E4, ℝ)) : lift (s + t) = lift s + lift t := by simp [lift]

theorem lift_smul (c : ℝ) (s : 𝓢(E4, ℝ)) : lift (c • s) = (c : ℂ) • lift s := by
  rw [lift, lift, ← map_smul]
  congr 1
  ext p; simp

/-- `s ↦ ⟪v, s(H, P) v⟫` for real symbols `s`. -/
def form (v : H) : 𝓢(E4, ℝ) →ₗ[ℝ] ℝ where
  toFun s := (⟪v, Band.smear U (lift s) v⟫_ℂ).re
  map_add' s t := by rw [lift_add, Band.smear_add, inner_add_right, add_re]
  map_smul' c s := by
    rw [lift_smul, Band.smear_smul, inner_smul_right, re_ofReal_mul]; rfl

theorem form_eq (v : H) (s : 𝓢(E4, ℝ)) : ⟪v, Band.smear U (lift s) v⟫_ℂ = (form U v s : ℂ) := by
  have h := Energy.smear_symm U (lift s) (fun p => ⟨s p, symbol_lift s p⟩) v v
  rw [← inner_conj_symm] at h
  exact (conj_eq_iff_re.mp h).symm

/-- A test function from the real and the imaginary part of its symbol. -/
theorem lift_re_im (f : Test) : f = lift (SchwartzMap.postcompCLM reCLM (Lorentz.sym f)) +
    I • lift (SchwartzMap.postcompCLM imCLM (Lorentz.sym f)) := by
  refine Band.symbol_inj (funext fun p => ?_)
  rw [← Lorentz.sym_apply, ← Lorentz.sym_apply]
  have q (a c : Test) : Lorentz.sym (a + I • c) = Lorentz.sym a + I • Lorentz.sym c := by
    simp [Lorentz.sym, FourierTransform.fourier_add, FourierTransform.fourier_smul]
  rw [q, _root_.add_apply, _root_.smul_apply]
  simp only [Lorentz.sym_apply (lift _), symbol_lift, SchwartzMap.postcompCLM_apply, reCLM_apply, imCLM_apply,
    smul_eq_mul]
  rw [mul_comm, re_add_im]

end GoT.VectorMeasure

open GoT GoT.VectorMeasure in
theorem GoT.Proof.VectorMeasure : GoT.Stmt.SymbolBound → GoT.Stmt.VectorMeasure := by
  intro bound H _ _ _ U sp v
  have b (s : 𝓢(E4, ℝ)) (C : ℝ) (h : ∀ p ∈ forwardCone, |s p| ≤ C) : |form U v s| ≤ C * ‖v‖ ^ 2 := by
    have k := bound H U forwardCone Band.isClosed_forwardCone sp (lift s) C (fun p hp => by
      rw [symbol_lift, norm_real]; exact h p hp) v
    rw [← Real.norm_eq_abs, ← norm_real, ← form_eq]
    refine (norm_inner_le_norm _ _).trans ?_
    have := mul_le_mul_of_nonneg_left k (norm_nonneg v)
    rw [Band.smear_apply]
    linarith
  obtain ⟨μ, fin, supp, hμ⟩ := exists_measure (form U v) (C := ‖v‖ ^ 2) (by positivity)
    (fun s => (b s _ fun p _ => s.toBoundedContinuousFunction.norm_coe_le_norm p).trans
      (mul_comm _ _).le)
    (fun s k hk => by
      have e : lift k = Band.conv (lift s) (lift s) := Band.symbol_inj (funext fun p => by
        rw [Band.symbol_conv, symbol_lift, symbol_lift, hk, ofReal_mul])
      change 0 ≤ (⟪v, Band.smear U (lift k) v⟫_ℂ).re
      rw [e, Band.smear_conv, ← Energy.smear_symm U (lift s) fun p => ⟨s p, symbol_lift s p⟩]
      exact inner_self_nonneg (𝕜 := ℂ))
    Band.isClosed_forwardCone
    (fun s h => abs_nonpos_iff.mp ((b s 0 fun p hp => by rw [h p hp, abs_zero]).trans (by simp)))
  refine ⟨μ, fin, supp, ?_⟩
  -- complex symbols
  have all (f : Test) : ⟪v, Band.smear U f v⟫_ℂ = ∫ p, PoincareRep.symbol f p ∂μ := by
    let a : 𝓢(E4, ℝ) := SchwartzMap.postcompCLM reCLM (Lorentz.sym f)
    let c : 𝓢(E4, ℝ) := SchwartzMap.postcompCLM imCLM (Lorentz.sym f)
    have ha (p) : a p = (PoincareRep.symbol f p).re := by simp [a, Lorentz.sym_apply]
    have hc (p) : c p = (PoincareRep.symbol f p).im := by simp [c, Lorentz.sym_apply]
    have int (s : 𝓢(E4, ℝ)) : Integrable (fun p => (s p : ℂ)) μ :=
      (s.toBoundedContinuousFunction.integrable μ).ofReal
    have e : f = lift a + I • lift c := by
      refine Band.symbol_inj (funext fun p => ?_)
      have q : PoincareRep.symbol (lift a + I • lift c) p = (a p : ℂ) + I * c p := by
        rw [← Lorentz.sym_apply]
        have : Lorentz.sym (lift a + I • lift c) = Lorentz.sym (lift a) + I • Lorentz.sym (lift c) := by
          simp [Lorentz.sym, FourierTransform.fourier_add, FourierTransform.fourier_smul]
        rw [this]
        simp [Lorentz.sym_apply, symbol_lift]
      rw [q, ha, hc, mul_comm, re_add_im]
    calc _ = ⟪v, Band.smear U (lift a + I • lift c) v⟫_ℂ := by rw [← e]
      _ = (form U v a : ℂ) + I * form U v c := by
        rw [Band.smear_add, Band.smear_smul, inner_add_right, inner_smul_right, form_eq, form_eq]
      _ = ∫ p, ((a p : ℂ) + I * c p) ∂μ := by
        rw [integral_add (int a) ((int c).const_mul I), integral_const_mul, ← hμ, ← hμ,
          ← integral_complex_ofReal, ← integral_complex_ofReal]
      _ = _ := integral_congr_ae (Eventually.of_forall fun p => by
        change (a p : ℂ) + I * c p = _
        rw [ha, hc, mul_comm, re_add_im])
  -- both sides are continuous in `x`
  have c1 : Continuous fun x => ⟪v, U.trans x v⟫_ℂ := continuous_const.inner (U.trans_continuous v)
  have c2 : Continuous fun x => ∫ p, character x p ∂μ :=
    continuous_of_dominated (bound := fun _ => 1)
      (fun x => (character_continuous.comp (Continuous.prodMk_right x)).aestronglyMeasurable)
      (fun x => Eventually.of_forall fun p => (norm_character x p).le) (integrable_const _)
      (Eventually.of_forall fun p => character_continuous.comp (Continuous.prodMk_left p))
  refine congrFun ((c1.ae_eq_iff_eq volume c2).mp
    (ae_eq_of_integral_contDiff_smul_eq c1.locallyIntegrable c2.locallyIntegrable fun g sm cs => ?_))
  let f : Test := (cs.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)).toSchwartzMap (ofRealCLM.contDiff.comp sm)
  have hf (x) : f x = (g x : ℂ) := rfl
  have l : ∫ x, g x • ⟪v, U.trans x v⟫_ℂ = ⟪v, Band.smear U f v⟫_ℂ := by
    rw [Band.smear_apply, ← integral_inner (U.smear_integrable f v)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change g x • _ = ⟪v, (g x : ℂ) • U.trans x v⟫_ℂ
    rw [inner_smul_right, real_smul]
  rw [l, all]
  have int : Integrable (Function.uncurry fun (p x : E4) => f x * character x p) (μ.prod volume) := by
    have i : Integrable (fun q : E4 × E4 => (1 : ℂ) * f q.2) (μ.prod volume) :=
      (integrable_const (1 : ℂ)).mul_prod f.integrable
    simp only [one_mul] at i
    exact i.mul_bdd (c := 1) (character_continuous.comp continuous_swap).aestronglyMeasurable
      (Eventually.of_forall fun q => (norm_character _ _).le)
  calc _ = ∫ p, (∫ x, f x * character x p) ∂μ := rfl
    _ = ∫ x, ∫ p, f x * character x p ∂μ := integral_integral_swap int
    _ = _ := integral_congr_ae (Eventually.of_forall fun x => by
      change ∫ p, f x * character x p ∂μ = g x • ∫ p, character x p ∂μ
      rw [integral_const_mul, hf, real_smul])
