import GoT.Compat
import GoT.Lib.Band
import GoT.Lib.Lorentz
import GoT.Stmt.CalculusLaws

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory

namespace GoT.CalculusLaws

open PoincareRep

theorem character_add (x y p : E4) : character (x + y) p = character x p * character y p := by
  unfold character
  rw [← Complex.exp_add]; congr 1
  simp [Fin.sum_univ_three]; ring

theorem character_norm (x p : E4) : ‖character x p‖ = 1 := by
  unfold character; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem character_bdd (x : E4) : BddSymbol (character x) :=
  ⟨by unfold character; fun_prop, 1, fun p => (character_norm x p).le⟩

theorem character_lorentz (A : SL2) (x p : E4) :
    character (lorentz A x) (lorentz A p) = character x p := by
  have := Lorentz.mdot_lorentz A x p
  simp only [Lorentz.mdot] at this
  unfold character
  rw [this]

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {U : PoincareRep H} (c : U.BorelCalculus)

theorem cone_meas : MeasurableSet forwardCone := by
  have a : Measurable fun p : E4 => p 0 := by fun_prop
  have b : Measurable spaceSq := by unfold spaceSq; fun_prop
  exact (measurableSet_le measurable_const a).inter (measurableSet_le b (a.pow_const 2))

theorem ind_bdd (E : ℝ) : BddSymbol ({p : E4 | p 0 ≤ E}.indicator 1) := by
  refine ⟨measurable_one.indicator (measurableSet_le (by fun_prop) (by fun_prop)), 1, fun p => ?_⟩
  by_cases h : p ∈ {p : E4 | p 0 ≤ E} <;> simp [h]

theorem mul_bdd {f g} (hf : BddSymbol f) (hg : BddSymbol g) : BddSymbol fun p => f p * g p := by
  obtain ⟨a, C, hC⟩ := hf
  obtain ⟨b, D, hD⟩ := hg
  exact ⟨a.mul b, C * D, fun p => by
    rw [norm_mul]; exact mul_le_mul (hC p) (hD p) (norm_nonneg _) ((norm_nonneg _).trans (hC p))⟩

include c in
/-- Only values on the cone matter. -/
theorem cone_bound {f} (hf : BddSymbol f) {C : ℝ} (C0 : 0 ≤ C) (h : ∀ p ∈ forwardCone, ‖f p‖ ≤ C) :
    ‖c.read f‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ C0 fun v => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  have := c.finite v
  have one := c.square (fun _ => 1) ⟨measurable_const, 1, by simp⟩ v
  rw [c.one] at one
  have ae : ∀ᵐ p ∂c.μ v, ‖f p‖ ^ 2 ≤ C ^ 2 * ‖(1:ℂ)‖ ^ 2 := by
    have : ∀ᵐ p ∂c.μ v, p ∈ forwardCone := by rw [ae_iff]; exact c.support v
    filter_upwards [this] with p hp
    simpa using pow_le_pow_left₀ (norm_nonneg _) (h p hp) 2
  rw [c.square f hf, mul_pow, show ‖v‖ ^ 2 = ∫ _, ‖(1:ℂ)‖ ^ 2 ∂c.μ v from one, ← integral_const_mul]
  obtain ⟨D, hD⟩ := hf.2
  refine integral_mono_ae (Integrable.of_bound (by exact (hf.1.norm.pow_const 2).aestronglyMeasurable) (D ^ 2)
    (.of_forall fun p => ?_)) (integrable_const _) ae
  simpa using pow_le_pow_left₀ (norm_nonneg _) (hD p) 2

theorem const_bdd (a : ℂ) : BddSymbol fun _ => a := ⟨measurable_const, ‖a‖, fun _ => le_rfl⟩

theorem add_bdd {f g} (hf : BddSymbol f) (hg : BddSymbol g) : BddSymbol fun p => f p + g p := by
  obtain ⟨a, C, hC⟩ := hf
  obtain ⟨b, D, hD⟩ := hg
  exact ⟨a.add b, C + D, fun p => (norm_add_le _ _).trans (add_le_add (hC p) (hD p))⟩

theorem test_bdd (f : Test) : BddSymbol f :=
  ⟨f.continuous.measurable, SchwartzMap.seminorm ℝ 0 0 f, fun p => SchwartzMap.norm_le_seminorm ℝ f p⟩

theorem symbol_bdd (f : Test) : BddSymbol (symbol f) := by
  rw [← Band.coe_sym]; exact test_bdd _

theorem bdd_integrable {f} (hf : BddSymbol f) (v : H) : Integrable f (c.μ v) := by
  have := c.finite v
  obtain ⟨a, C, hC⟩ := hf
  exact Integrable.of_bound a.aestronglyMeasurable C (.of_forall hC)

/-- `read f v` vanishes exactly when `f` does, for the measure of `v`. -/
theorem read_eq_zero {f} (hf : BddSymbol f) (v : H) : c.read f v = 0 ↔ ∀ᵐ p ∂c.μ v, f p = 0 := by
  have := c.finite v
  obtain ⟨C, hC⟩ := hf.2
  have i : Integrable (fun p => ‖f p‖ ^ 2) (c.μ v) :=
    Integrable.of_bound (hf.1.norm.pow_const 2).aestronglyMeasurable (C ^ 2) (.of_forall fun p => by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hC p) 2)
  rw [← norm_eq_zero, ← sq_eq_zero_iff, c.square f hf,
    integral_eq_zero_iff_of_nonneg (fun _ => by positivity) i]
  refine eventually_congr (.of_forall fun p => ?_)
  simp

/-- Operators with the same quadratic form are equal. -/
theorem op_ext {S T : H →L[ℂ] H} (h : ∀ v, ⟪v, S v⟫_ℂ = ⟪v, T v⟫_ℂ) : S = T := by
  have : ((S - T : H →L[ℂ] H) : H →ₗ[ℂ] H) = 0 := by
    refine (inner_map_self_eq_zero _).mp fun v => ?_
    rw [← inner_conj_symm]
    simp [inner_sub_right, h]
  exact sub_eq_zero.mp (ContinuousLinearMap.coe_injective this)

variable [CompleteSpace H]

/-- Smeared translations are read from their symbols. -/
theorem smear_read (f : Test) : Band.smear U f = c.read (symbol f) := by
  refine op_ext fun v => ?_
  have := c.finite v
  rw [c.measure _ (symbol_bdd f), Band.smear_apply, ← integral_inner (U.smear_integrable f v)]
  have cc : Continuous fun q : E4 × E4 => character q.1 q.2 := by unfold character; fun_prop
  have i : Integrable (Function.uncurry fun (x p : E4) => f x * character x p) (volume.prod (c.μ v)) := by
    have a : Integrable (fun q : E4 × E4 => f q.1) (volume.prod (c.μ v)) := by
      simpa using (f.integrable (μ := volume)).mul_prod (integrable_const (μ := c.μ v) (1 : ℂ))
    exact a.mul_bdd (c := 1) cc.aestronglyMeasurable (.of_forall fun q => (character_norm _ _).le)
  calc ∫ x, ⟪v, f x • U.trans x v⟫_ℂ = ∫ x, ∫ p, f x * character x p ∂c.μ v := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only
        rw [inner_smul_right, ← c.trans, c.measure _ (character_bdd x), integral_const_mul]
    _ = ∫ p, (∫ x, f x * character x p) ∂c.μ v := integral_integral_swap i
    _ = _ := rfl

theorem low (E : ℝ) (v : H) : v ∈ U.low E ↔ c.read ({p | p 0 ≤ E}.indicator 1) v = v := by
  rw [Band.mem_low]
  constructor
  · intro h
    have co : Continuous fun p : E4 => p 0 := by fun_prop
    let K : ℕ → Set E4 := fun n => Metric.closedBall 0 n ∩ {p | E + 1 / ((n : ℝ) + 1) ≤ p 0}
    have hK (n) : c.μ v (K n) = 0 := by
      have k : IsCompact (K n) := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const co)
      obtain ⟨χ, -, s, o, -⟩ := Band.exists_cutoff k (W := {p | E < p 0}) (isOpen_lt continuous_const co)
        fun p hp => lt_of_lt_of_le (lt_add_of_pos_right E (by positivity)) hp.2
      have z := h (Band.ofSym χ) (by
        rw [Band.symbol_ofSym, Set.disjoint_left]
        exact fun p hp hE => absurd (show E < p 0 from s hp) (not_lt.mpr hE))
      rw [smear_read c, Band.symbol_ofSym, read_eq_zero c (test_bdd χ), ae_iff] at z
      refine measure_mono_null (fun p hp => ?_) z
      have : χ p = 1 := (eventually_nhdsSet_iff_forall.mp o p hp).self_of_nhds
      simp [this]
    have hU : ∀ᵐ p ∂c.μ v, p 0 ≤ E := by
      rw [ae_iff]
      refine measure_mono_null (fun p hp => ?_) (measure_iUnion_null hK)
      have hp : E < p 0 := not_le.mp hp
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hp)
      obtain ⟨l, hl⟩ := exists_nat_ge ‖p‖
      refine Set.mem_iUnion.mpr ⟨max m l, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff]; exact hl.trans (by exact_mod_cast le_max_right m l)
      · have : 1 / (((max m l : ℕ) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
          gcongr; exact le_max_left m l
        show E + 1 / (((max m l : ℕ) : ℝ) + 1) ≤ p 0
        linarith
    have b := add_bdd (ind_bdd E) (mul_bdd (const_bdd (-1)) (const_bdd 1))
    have z := (read_eq_zero c b v).mpr (by filter_upwards [hU] with p hp; simp [hp])
    rw [c.add _ _ (ind_bdd E) (mul_bdd (const_bdd (-1)) (const_bdd 1)), c.smul _ _ (const_bdd 1), c.one] at z
    simpa [← sub_eq_add_neg, sub_eq_zero] using z
  · intro h f hf
    rw [smear_read c, ← h, ← GoT.mul_apply_eq_comp, ← c.mul _ _ (symbol_bdd f) (ind_bdd E),
      read_eq_zero c (mul_bdd (symbol_bdd f) (ind_bdd E))]
    refine .of_forall fun p => ?_
    by_cases hp : p ∈ {p : E4 | p 0 ≤ E}
    · have : symbol f p = 0 := by
        by_contra n
        exact Set.disjoint_left.mp hf (subset_tsupport _ n) hp
      simp [this]
    · simp [Set.indicator_of_not_mem hp]

omit [CompleteSpace H] in
theorem covariant (A : SL2) {f} (hf : BddSymbol f) (v : H) :
    U.lor A (c.read (fun p => f (lorentz A p)) v) = c.read f (U.lor A v) := by
  have mL : Measurable (lorentz A) := (Lorentz.lorE A).continuous.measurable
  have hf' : BddSymbol fun p => f (lorentz A p) := ⟨hf.1.comp mL, hf.2.imp fun C h p => h _⟩
  have m (v : H) : (c.μ v).map (lorentz A) = c.μ (U.lor A v) := by
    have := c.finite v
    have := c.finite (U.lor A v)
    refine Measure.ext_of_charFun (funext fun t => ?_)
    let x : E4 := (WithLp.equiv 2 _).symm fun i => if i = 0 then t i else -t i
    have e (p : E4) : cexp (⟪p, t⟫_ℝ * I) = character x p := by
      unfold character
      rw [mul_comm]
      congr 3
      simp only [PiLp.inner_apply, Fin.sum_univ_succ (n := 3), x]
      simp [Fin.succ_ne_zero, sub_eq_add_neg]
    simp only [charFun_apply, e]
    rw [integral_map mL.aemeasurable (character_bdd x).1.aestronglyMeasurable,
      ← c.measure _ (character_bdd x)]
    have k : ∀ p, character x (lorentz A p) = character (lorentz A⁻¹ x) p := fun p => by
      rw [← character_lorentz A (lorentz A⁻¹ x), Lorentz.lorentz_mul, mul_inv_cancel, Lorentz.lorentz_one]
    simp only [k]
    rw [← c.measure _ (character_bdd _), c.trans, c.trans, ← (U.lor A).inner_map_map, U.covariant,
      Lorentz.lorentz_mul, mul_inv_cancel, Lorentz.lorentz_one]
  have o : c.read (fun p => f (lorentz A p)) =
      ((U.lor A).symm.toContinuousLinearEquiv : H →L[ℂ] H).comp
        ((c.read f).comp ((U.lor A).toContinuousLinearEquiv : H →L[ℂ] H)) := by
    refine op_ext fun v => ?_
    rw [c.measure _ hf']
    have : ∫ p, f (lorentz A p) ∂c.μ v = ⟪U.lor A v, c.read f (U.lor A v)⟫_ℂ := by
      rw [c.measure _ hf, ← m, integral_map mL.aemeasurable hf.1.aestronglyMeasurable]
    rw [this, ← (U.lor A).symm.inner_map_map]
    simp
  rw [o]; simp

theorem comp_le {p : E4} {E : ℝ} (h : p ∈ forwardCone) (e : p 0 ≤ E) (i : Fin 4) : |p i| ≤ E :=
  (Band.abs_le_of_cone h i).trans e

/-- The sign of the generator in `character`. -/
def sg (μ : Fin 4) : ℂ := if μ = 0 then I else -I

theorem character_line (μ : Fin 4) (t : ℝ) (p : E4) :
    character (t • EuclideanSpace.single μ 1) p = cexp (t * (sg μ * p μ)) := by
  unfold character sg
  congr 1
  fin_cases μ <;> simp [Fin.sum_univ_three] <;> ring

theorem generator {f} (hf : BddSymbol f) (E : ℝ) (hE : ∀ p, E < p 0 → f p = 0) (v : H) (w : U.smooth)
    (μ : Fin 4) (hw : (w : H) = c.read f v) :
    (U.P μ w : H) = c.read (fun p => p μ * f p * forwardCone.indicator 1 p) v := by
  classical
  obtain ⟨C, hC⟩ := hf.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have gm : Measurable fun p : E4 => (p μ : ℂ) * f p * forwardCone.indicator 1 p := by
    have : Measurable fun p : E4 => (p μ : ℂ) := by fun_prop
    exact (this.mul hf.1).mul (measurable_one.indicator cone_meas)
  have gb : BddSymbol fun p : E4 => (p μ : ℂ) * f p * forwardCone.indicator 1 p := by
    refine ⟨gm, |E| * C, fun p => ?_⟩
    by_cases hp : p ∈ forwardCone
    · rcases lt_or_ge E (p 0) with h | h
      · dsimp only; rw [hE p h]; simp; positivity
      · simp only [hp, Set.indicator_of_mem, Pi.one_apply, mul_one, norm_mul, norm_real, Real.norm_eq_abs]
        exact mul_le_mul ((comp_le hp h μ).trans (le_abs_self E)) (hC p) (norm_nonneg _) (abs_nonneg _)
    · simp only [Set.indicator_of_not_mem hp, mul_zero, norm_zero]; positivity
  set g : E4 → ℂ := fun p => (p μ : ℂ) * f p * forwardCone.indicator 1 p with hg
  let u : ℝ → E4 := fun t => t • EuclideanSpace.single μ 1
  -- the second order estimate
  have est (t : ℝ) (ht : |t| * (|E| + 1) ≤ 1) :
      ‖U.trans (u t) w - w - t • (sg μ • c.read g v)‖ ≤ (|E| ^ 2 * C * ‖v‖) * ‖t ^ 2‖ := by
    have b1 := mul_bdd (character_bdd (u t)) hf
    have b2 := mul_bdd (const_bdd (-1)) hf
    have b3 := mul_bdd (const_bdd (-(t * sg μ))) gb
    have e : U.trans (u t) w - w - t • (sg μ • c.read g v) = c.read (fun p =>
        (character (u t) p * f p + (-1) * f p) + (-(t * sg μ)) * g p) v := by
      rw [c.add _ _ (add_bdd b1 b2) b3, c.add _ _ b1 b2, c.smul _ _ hf, c.smul _ _ gb,
        c.mul _ _ (character_bdd _) hf, hw, ← c.trans]
      simp only [GoT.add_apply, GoT.smul_apply, GoT.mul_apply_eq_comp, ← Complex.coe_smul]
      module
    rw [e]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (cone_bound c (add_bdd (add_bdd b1 b2) b3) (C := |E| ^ 2 * C * t ^ 2) (by positivity) fun p hp => ?_)
      (norm_nonneg v))).trans (le_of_eq (by rw [Real.norm_of_nonneg (sq_nonneg t)]; ring))
    rcases lt_or_ge E (p 0) with h | h
    · simp only [hg, hE p h]; simp; positivity
    · have pE : |p μ| ≤ |E| := (comp_le hp h μ).trans (le_abs_self E)
      have sn : ‖sg μ‖ = 1 := by unfold sg; split_ifs <;> simp
      have zn : ‖(t : ℂ) * (sg μ * p μ)‖ = |t| * |p μ| := by simp [sn]
      have q := Complex.norm_exp_sub_one_sub_id_le (x := (t : ℂ) * (sg μ * p μ)) (by
        rw [zn]
        exact (mul_le_mul_of_nonneg_left (pE.trans (by linarith)) (abs_nonneg t)).trans ht)
      have r : (character (u t) p * f p + (-1) * f p) + (-(t * sg μ)) * g p =
          (cexp (t * (sg μ * p μ)) - 1 - t * (sg μ * p μ)) * f p := by
        simp only [hg, u, character_line, hp, Set.indicator_of_mem, Pi.one_apply]; ring
      rw [r, norm_mul]
      rw [zn] at q
      calc _ ≤ (|t| * |p μ|) ^ 2 * C := mul_le_mul q (hC p) (norm_nonneg _) (by positivity)
        _ ≤ (|t| * |E|) ^ 2 * C := by gcongr
        _ = _ := by rw [mul_pow, sq_abs t]; ring
  have z : U.trans 0 (w : H) = w := by
    rw [← c.trans, show character 0 = fun _ => 1 from funext fun p => by simp [character], c.one]; rfl
  have d1 : HasDerivAt (fun t : ℝ => U.trans (u t) w) (sg μ • c.read g v) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have o : (fun t : ℝ => t ^ 2) =o[𝓝 0] fun t : ℝ => t := by
      simpa only [pow_one] using Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (m := 1) (n := 2) (by norm_num)
    refine (Asymptotics.IsBigO.of_bound (|E| ^ 2 * C * ‖v‖) ?_).trans_isLittleO o
    have : Tendsto (fun t : ℝ => |t| * (|E| + 1)) (𝓝 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => |t| * (|E| + 1) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [this.eventually_le_const one_pos] with t ht
    have u0 : u 0 = 0 := zero_smul ℝ _
    simpa [u0, z] using est t ht
  have d2 : HasDerivAt (fun t : ℝ => U.trans (u t) w)
      (fderiv ℝ (fun x => U.trans x (w : H)) 0 (EuclideanSpace.single μ 1)) 0 := by
    have s : ContDiff ℝ ∞ fun x => U.trans x (w : H) := w.2
    have h1 : HasFDerivAt (fun x => U.trans x (w : H)) (fderiv ℝ (fun x => U.trans x (w : H)) 0) (u 0) := by
      rw [show u 0 = 0 from zero_smul ℝ _]
      exact ((s.differentiable (by simp)).differentiableAt).hasFDerivAt
    have h2 : HasDerivAt u (EuclideanSpace.single μ 1) 0 := by
      simpa [u] using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single μ (1 : ℝ))
    exact h1.comp_hasDerivAt 0 h2
  have p : (U.P μ w : H) = (if μ = 0 then -I else I) •
      fderiv ℝ (fun x => U.trans x (w : H)) 0 (EuclideanSpace.single μ 1) := rfl
  rw [p, d2.unique d1, smul_smul]
  have : (if μ = 0 then -I else I) * sg μ = 1 := by unfold sg; split_ifs <;> simp
  rw [this, one_smul]
end

end GoT.CalculusLaws

theorem GoT.Proof.CalculusLaws : GoT.Stmt.CalculusLaws := fun _ _ _ _ _ c =>
  ⟨GoT.CalculusLaws.low c, fun _ hf E hE v w μ hw => GoT.CalculusLaws.generator c hf E hE v w μ hw,
    fun A _ hf v => GoT.CalculusLaws.covariant c A hf v⟩
