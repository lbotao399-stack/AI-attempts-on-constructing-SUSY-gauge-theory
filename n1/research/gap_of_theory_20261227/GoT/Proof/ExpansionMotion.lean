import GoT.Compat
import GoT.Lib.Expand
import GoT.Lib.Deriv
import GoT.Stmt.FieldTranslation
import GoT.Stmt.EnergyDense
import GoT.Stmt.PointField
import GoT.Stmt.ExpansionMotion

/-!
# Proof of `ExpansionMotion`

`⟨w, φ_V(f(· - x(t))) φ_W(g(· - y(t))) v⟩` is a differentiable function of `t` (`two_deriv`), so its change is the
integral of its derivative. The remainder clause holds for each shrinking sequence, hence for all densities near the
points (`at_pair`), and uniformly on compact sets of pairs (`uniform`). Insert the three expansions (`forms`) and
compare labels at the origin (`Expand.bound_of_forms`). Only `Separation` and `PointField` are used.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace GoT.LineDeriv
open Complex Matrix Filter Topology

namespace GoT.ExpansionMotion

open Theory

/-! ## Differentiating along a curve of translations -/

open Deriv

/-- the unit vector of a coordinate -/
abbrev un (μ : Fin 4) : E4 := EuclideanSpace.single μ (1 : ℝ)

theorem vec_sum (a : E4) : a = ∑ μ, a μ • un μ := by
  ext ν
  fin_cases ν <;> simp [Fin.sum_univ_four]

theorem ld_sum (a : E4) (f : Test) : ∂_{a} f = ∑ μ, (a μ : ℂ) • ∂_{un μ} f := by
  ext x
  have e : (∑ μ, (a μ : ℂ) • ∂_{un μ} f : Test) x = ∑ μ, (a μ : ℂ) * fderiv ℝ f x (un μ) := by
    rw [GoT.sum_apply]
    rfl
  rw [e]
  change fderiv ℝ f x a = _
  conv_lhs => rw [vec_sum a, map_sum]
  simp only [map_smul, Complex.real_smul]

theorem semi_sum (k n : ℕ) (a : E4) (F : Fin 4 → Test) (M : Fin 4 → ℝ)
    (h : ∀ μ, SchwartzMap.seminorm ℂ k n (F μ) ≤ M μ) :
    SchwartzMap.seminorm ℂ k n (∑ μ, (a μ : ℂ) • F μ) ≤ ‖a‖ * ∑ μ, M μ := by
  rw [Finset.mul_sum]
  refine (Finset.le_sum_of_subadditive (SchwartzMap.seminorm ℂ k n) (map_zero _) (map_add_le_add _) _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  rw [map_smul_eq_mul, norm_real]
  exact mul_le_mul (PiLp.norm_apply_le a μ) (h μ) (apply_nonneg _ _) (norm_nonneg a)

theorem dir (k n : ℕ) (f : Test) : ∃ M, 0 ≤ M ∧ ∀ a y : E4, ‖y‖ ≤ 1 →
    SchwartzMap.seminorm ℂ k n (tr y (∂_{a} f)) ≤ M * ‖a‖ := by
  choose M M0 hM using fun μ => semi_tr k n (∂_{un μ} f) 1 zero_le_one
  refine ⟨∑ μ, M μ, Finset.sum_nonneg fun μ _ => M0 μ, fun a y hy => ?_⟩
  rw [ld_sum, map_sum]
  simp only [map_smul]
  rw [mul_comm]
  exact semi_sum k n a _ M fun μ => hM μ y hy

/-- First order, uniformly in the direction. -/
theorem first' (k n : ℕ) (f : Test) : ∃ C, 0 ≤ C ∧ ∀ a : E4, ‖a‖ ≤ 1 →
    SchwartzMap.seminorm ℂ k n (tr a f - f) ≤ C * ‖a‖ := by
  obtain ⟨M, M0, hM⟩ := dir k n f
  refine ⟨M, M0, fun a ha => ?_⟩
  have := mean k n (fun r => tr (r • a) f) (fun r => -tr (r • a) (∂_{a} f)) 1 (M * ‖a‖) (by positivity)
    (fun m x r => by
      rw [LineDeriv.iteratedLineDerivOp_neg]
      exact deriv_tr f a m x r)
    (fun r hr => by
      rw [map_neg_eq_map]
      refine hM _ _ ?_
      rw [norm_smul, Real.norm_eq_abs]
      rw [abs_one] at hr
      exact mul_le_one₀ hr (norm_nonneg a) ha)
  simpa [tr_zero] using this

/-- Second order, uniformly in the direction. -/
theorem second' (k n : ℕ) (f : Test) : ∃ C, 0 ≤ C ∧ ∀ a : E4, ‖a‖ ≤ 1 →
    SchwartzMap.seminorm ℂ k n (tr a f - f + ∂_{a} f) ≤ C * ‖a‖ ^ 2 := by
  choose M M0 hM using fun μ => first' k n (∂_{un μ} f)
  refine ⟨∑ μ, M μ, Finset.sum_nonneg fun μ _ => M0 μ, fun a ha => ?_⟩
  have := mean k n (fun r => tr (r • a) f - (-(r : ℂ)) • ∂_{a} f)
    (fun r => ∂_{a} f - tr (r • a) (∂_{a} f)) 1 (‖a‖ * ∑ μ, M μ * ‖a‖)
    (mul_nonneg (norm_nonneg a) (Finset.sum_nonneg fun μ _ => mul_nonneg (M0 μ) (norm_nonneg a)))
    (fun m x r => by
      simp only [ild_sub, LineDeriv.iteratedLineDerivOp_smul]
      have c := deriv_tr f a m x r
      have b : HasDerivAt (fun r : ℝ => (-(r : ℂ)) * ∂^{m} (∂_{a} f) x) (-1 * ∂^{m} (∂_{a} f) x) r :=
        ((hasDerivAt_id r).ofReal_comp.neg).mul_const _
      refine (c.sub b).congr_deriv ?_
      change _ = ∂^{m} (∂_{a} f) x - ∂^{m} (tr (r • a) (∂_{a} f)) x
      ring)
    (fun r hr => by
      rw [abs_one] at hr
      have na : ‖r • a‖ ≤ ‖a‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg a) hr
      rw [map_sub_rev, ld_sum, map_sum, ← Finset.sum_sub_distrib]
      simp only [map_smul, ← smul_sub]
      refine semi_sum k n a _ (fun μ => M μ * ‖a‖) fun μ => (hM μ _ (na.trans ha)).trans ?_
      exact mul_le_mul_of_nonneg_left na (M0 μ))
  convert this using 1
  · congr 1
    simp only [neg_smul, sub_neg_eq_add, ofReal_zero, zero_smul, neg_zero, sub_zero, tr_zero, ofReal_one,
      one_smul]
    abel
  · rw [← Finset.sum_mul, abs_one]; ring

theorem second_sup' (S : Finset (ℕ × ℕ)) (f : Test) : ∃ C, 0 ≤ C ∧ ∀ a : E4, ‖a‖ ≤ 1 →
    S.sup (schwartzSeminormFamily ℂ E4 ℂ) (tr a f - f + ∂_{a} f) ≤ C * ‖a‖ ^ 2 := by
  choose C C0 hC using fun i : ℕ × ℕ => second' i.1 i.2 f
  refine ⟨∑ i ∈ S, C i, Finset.sum_nonneg fun i _ => C0 i, fun a ha => ?_⟩
  refine Seminorm.finset_sup_apply_le (by have := Finset.sum_nonneg fun i (_ : i ∈ S) => C0 i; positivity)
    fun i hi => (hC i a ha).trans ?_
  gcongr
  exact Finset.single_le_sum (fun i _ => C0 i) hi

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- the derivative of `a ↦ L (tr a f)` -/
def dL (L : Test →ₗ[ℂ] H) (f : Test) : E4 →L[ℝ] H :=
  ∑ μ, (EuclideanSpace.proj μ : E4 →L[ℝ] ℝ).smulRight (-L (∂_{un μ} f))

theorem dL_apply (L : Test →ₗ[ℂ] H) (f : Test) (a : E4) :
    dL L f a = ∑ μ, a μ • -L (∂_{un μ} f) := by
  simp [dL]

theorem dL_eq (L : Test →ₗ[ℂ] H) (f : Test) (a : E4) : dL L f a = -L (∂_{a} f) := by
  rw [dL_apply, ld_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, smul_neg, Complex.coe_smul]

theorem fderiv_tr0 (L : Test →ₗ[ℂ] H) (S : Finset (ℕ × ℕ)) (C : ℝ)
    (b : ∀ f, ‖L f‖ ≤ C * S.sup (schwartzSeminormFamily ℂ E4 ℂ) f) (f : Test) :
    HasFDerivAt (fun a : E4 => L (tr a f)) (dL L f) 0 := by
  obtain ⟨D, D0, hD⟩ := second_sup' S f
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have o : (fun h : E4 => ‖h‖ ^ 2) =o[𝓝 0] fun h : E4 => h := by
    simpa using Asymptotics.isLittleO_norm_pow_id (E' := E4) (n := 2) one_lt_two
  refine Asymptotics.IsBigO.trans_isLittleO ?_ o
  refine Asymptotics.IsBigO.of_bound (|C| * D) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : E4) one_pos] with a ha
  have ha : ‖a‖ ≤ 1 := by simpa using ha
  have eq : L (tr (0 + a) f) - L (tr 0 f) - dL L f a = L (tr a f - f + ∂_{a} f) := by
    rw [map_add, map_sub, zero_add, tr_zero, dL_eq, sub_neg_eq_add]
  rw [eq, norm_pow, norm_norm]
  calc _ ≤ C * _ := b _
    _ ≤ |C| * _ := by gcongr; exact le_abs_self C
    _ ≤ |C| * (D * ‖a‖ ^ 2) := by gcongr; exact hD a ha
    _ = _ := by ring

theorem fderiv_tr (L : Test →ₗ[ℂ] H) (S : Finset (ℕ × ℕ)) (C : ℝ)
    (b : ∀ f, ‖L f‖ ≤ C * S.sup (schwartzSeminormFamily ℂ E4 ℂ) f) (f : Test) (a : E4) :
    HasFDerivAt (fun a : E4 => L (tr a f)) (dL L (tr a f)) a := by
  have k := fderiv_tr0 L S C b (tr a f)
  have s : HasFDerivAt (fun x : E4 => x - a) (ContinuousLinearMap.id ℝ E4) a :=
    (hasFDerivAt_id a).sub_const a
  have k' : HasFDerivAt (fun x : E4 => L (tr x (tr a f))) (dL L (tr a f)) (a - a) := by
    rwa [sub_self]
  have := HasFDerivAt.comp (f := fun x : E4 => x - a) a k' s
  rw [ContinuousLinearMap.comp_id] at this
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  change L (tr x f) = L (tr (x - a) (tr a f))
  congr 1
  ext z
  change f (z - x) = f (z - (x - a) - a)
  congr 1
  abel

theorem curve_tr (L : Test →ₗ[ℂ] H) (S : Finset (ℕ × ℕ)) (C : ℝ)
    (b : ∀ f, ‖L f‖ ≤ C * S.sup (schwartzSeminormFamily ℂ E4 ℂ) f) (f : Test) {x : ℝ → E4} {x' : E4}
    {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun t => L (tr (x t) f)) (∑ μ, x' μ • -L (∂_{un μ} (tr (x t) f))) t := by
  rw [← dL_apply]
  exact (fderiv_tr L S C b f (x t)).comp_hasDerivAt t hx

variable {T : Theory}

/-- a field on a vector, as a function of the test -/
def orb (V : T.L) (v : T.U.smooth) : Test →ₗ[ℂ] T.H :=
  T.U.smooth.subtype ∘ₗ (LinearMap.applyₗ v) ∘ₗ T.field V

theorem orb_apply (V : T.L) (v : T.U.smooth) (f : Test) : orb V v f = (T.field V f v : T.H) := rfl

theorem orb_bound (h : Core T) (V : T.L) (v : T.U.smooth) : ∃ (S : Finset (ℕ × ℕ)) (C : ℝ),
    ∀ f, ‖orb V v f‖ ≤ C * S.sup (schwartzSeminormFamily ℂ E4 ℂ) f := by
  obtain ⟨N, hN⟩ := h.field_bound V
  obtain ⟨C, S, b⟩ := hN 0
  refine ⟨S, C * ‖(T.U.energy (0 + N) v : T.H)‖, fun g => ?_⟩
  have := b g v
  rw [show T.U.energy 0 = 1 from pow_zero _] at this
  exact this.trans (le_of_eq (by ring))

theorem der_orb (h : Core T) (V : T.L) (v : T.U.smooth) (f : Test) {μ : Fin 4} (hμ : μ ≠ 0) :
    orb (T.der μ V) v f = -orb V v (∂_{un μ} f) := by
  rw [orb_apply, h.field_der V μ f (∂_{un μ} f) (fun x => rfl), if_neg hμ]
  simp [orb_apply]

theorem field_curve (h : Core T) (V : T.L) (v : T.U.smooth) (f : Test) {x : ℝ → E4} {x' : E4}
    {t : ℝ} (hx : HasDerivAt x x' t) (x0 : x' 0 = 0) :
    HasDerivAt (fun t => (T.field V (tr (x t) f) v : T.H))
      (∑ μ, x' μ • (T.field (T.der μ V) (tr (x t) f) v : T.H)) t := by
  obtain ⟨S, C, b⟩ := orb_bound h V v
  refine (curve_tr (orb V v) S C b f hx).congr_deriv (Finset.sum_congr rfl fun μ _ => ?_)
  by_cases hμ : μ = 0
  · rw [hμ, x0, zero_smul, zero_smul]
  · rw [← der_orb h V v _ hμ]; rfl

theorem field_cont (h : Core T) (V : T.L) (v : T.U.smooth) (f : Test) {x : ℝ → E4} (hx : Continuous x) :
    Continuous fun t => (T.field V (tr (x t) f) v : T.H) := by
  obtain ⟨S, C, b⟩ := orb_bound h V v
  exact (continuous_iff_continuousAt.mpr fun a => (fderiv_tr (orb V v) S C b f a).continuousAt).comp hx

theorem cj_tr (a : E4) (f : Test) : Deriv.cj (tr a f) = tr a (Deriv.cj f) := rfl

/-- matrix elements of a product of two moved fields -/
def two (V W : T.L) (w v : T.U.smooth) (f g : Test) (x y : E4) : ℂ :=
  ⟪(w : T.H), (T.field V (tr x f) (T.field W (tr y g) v) : T.H)⟫_ℂ

theorem two_eq (h : Core T) (V W : T.L) (w v : T.U.smooth) (f g : Test) (x y : E4) :
    two V W w v f g x y =
      ⟪(T.field (T.star V) (tr x (Deriv.cj f)) w : T.H), (T.field W (tr y g) v : T.H)⟫_ℂ := by
  rw [two, h.field_star V _ (Deriv.cj (tr x f)) (Deriv.cj_apply _), cj_tr]

theorem two_cont (h : Core T) (V W : T.L) (w v : T.U.smooth) (f g : Test) {x y : ℝ → E4}
    (hx : Continuous x) (hy : Continuous y) : Continuous fun t => two V W w v f g (x t) (y t) := by
  simp only [two_eq h]
  exact (field_cont h _ w _ hx).inner (field_cont h W v g hy)

theorem two_deriv (h : Core T) (V W : T.L) (w v : T.U.smooth) (f g : Test) {x y : ℝ → E4} {x' y' : E4}
    {t : ℝ} (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) (x0 : x' 0 = 0) (y0 : y' 0 = 0) :
    HasDerivAt (fun t => two V W w v f g (x t) (y t))
      (∑ μ, ((x' μ : ℂ) * two (T.der μ V) W w v f g (x t) (y t) +
        (y' μ : ℂ) * two V (T.der μ W) w v f g (x t) (y t))) t := by
  have b := field_curve h W v g hy y0
  obtain ⟨S, C, bd⟩ := orb_bound h (T.star V) w
  have a := curve_tr (orb (T.star V) w) S C bd (Deriv.cj f) hx
  have k := a.inner ℂ b
  have e : (fun t => two V W w v f g (x t) (y t)) = fun t =>
      ⟪orb (T.star V) w (tr (x t) (Deriv.cj f)), (T.field W (tr (y t) g) v : T.H)⟫_ℂ := by
    funext t; rw [two_eq h]; rfl
  rw [e]
  refine k.congr_deriv ?_
  rw [inner_sum, sum_inner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [add_comm]
  congr 1
  · by_cases hμ : μ = 0
    · rw [hμ, x0]; simp only [zero_smul, inner_zero_left, ofReal_zero, zero_mul]
    · rw [← Complex.coe_smul, inner_smul_left, conj_ofReal, inner_neg_left]
      congr 1
      rw [two, h.field_der V μ _ (∂_{un μ} (tr (x t) f)) (fun x => rfl), if_neg hμ]
      rw [show orb (T.star V) w (∂_{un μ} (tr (x t) (Deriv.cj f))) =
        (T.field (T.star V) (Deriv.cj (∂_{un μ} (tr (x t) f))) w : T.H) by rw [orb_apply, ← cj_tr, ld_cj]]
      rw [← h.field_star V _ _ (Deriv.cj_apply _)]
      simp [inner_neg_right]
  · rw [← Complex.coe_smul, inner_smul_right, two_eq h]
    rfl

/-! ## Uniform remainders -/

/-- a smooth probability density with support in a small ball -/
def Near (z : E4) (η : ℝ) (f : Test) : Prop :=
  (∀ y, 0 ≤ (f y).re ∧ (f y).im = 0) ∧ ∫ y, f y = 1 ∧ tsupport f ⊆ Metric.closedBall z η

theorem Near.mono {z z' : E4} {η η' : ℝ} {f : Test} (h : Near z η f) (k : η + dist z z' ≤ η') :
    Near z' η' f :=
  ⟨h.1, h.2.1, h.2.2.trans (Metric.closedBall_subset_closedBall' k)⟩

theorem Near.tr {η : ℝ} {f : Test} (h : Near 0 η f) (a : E4) : Near a η (Deriv.tr a f) := by
  refine ⟨fun y => h.1 (y - a), ?_, ?_⟩
  · change ∫ y, f (y - a) = 1
    rw [MeasureTheory.integral_sub_right_eq_self (fun y => f y) a]
    exact h.2.1
  · refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
    have : y - a ∈ Metric.closedBall (0 : E4) η := h.2.2 (subset_tsupport _ hy)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    rwa [Metric.mem_closedBall, dist_eq_norm]

variable {T : Theory}

/-- Matrix elements of densities near the origin are bounded. -/
theorem field_near (PF : Stmt.PointField) (h : Core T) (X : T.L) (w v : T.U.smooth) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ e, Near 0 1 e → ‖⟪(w : T.H), (T.field X e v : T.H)⟫_ℂ‖ ≤ M := by
  obtain ⟨N, C, Φ, -, H⟩ := PF T h X
  obtain ⟨cont, int⟩ := H w v
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E4) 1).exists_bound_of_continuousOn cont.continuousOn
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨M, M0, fun e he => ?_⟩
  obtain ⟨pos, one, supp⟩ := he
  rw [int e]
  have re : ∀ y, e y = ((e y).re : ℂ) := fun y => Complex.ext rfl (by simp [(pos y).2])
  have nrm : ∀ y, ‖e y‖ = (e y).re := fun y => by
    rw [re y, Complex.norm_real, Real.norm_of_nonneg (pos y).1, Complex.ofReal_re]
  have ie : MeasureTheory.Integrable (e : E4 → ℂ) := e.integrable
  have i1 : ∫ x, (e x).re = 1 := by
    have := integral_re ie
    simpa [one] using this
  refine (MeasureTheory.norm_integral_le_of_norm_le (ie.re.mul_const M) (Eventually.of_forall fun x => ?_)).trans
    (le_of_eq ?_)
  · by_cases hx : x ∈ tsupport e
    · rw [norm_mul, nrm]
      exact mul_le_mul_of_nonneg_left (hM x (supp hx)) (pos x).1
    · simp [image_eq_zero_of_nmem_tsupport hx]
  · change ∫ x, (e x).re * M = M
    rw [MeasureTheory.integral_mul_const, i1, one_mul]

/-- coordinates of labels of bounded dimension -/
theorem coords (h : Core T) (N : ℕ) : ∃ (d : ℕ) (b : Fin d → T.L) (l : Fin d → T.L →ₗ[ℂ] ℂ),
    (∀ i, b i ∈ T.dim N) ∧ ∀ X ∈ T.dim N, X = ∑ i, l i X • b i := by
  haveI := h.dim_finite N
  let B := Module.finBasis ℂ (T.dim N)
  choose l hl using fun i => LinearMap.exists_extend (B.coord i)
  refine ⟨_, fun i => (B i : T.L), l, fun i => (B i).2, fun X hX => ?_⟩
  have k := congrArg (Subtype.val) (B.sum_repr ⟨X, hX⟩)
  rw [Submodule.coe_sum] at k
  refine k.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Submodule.coe_smul]
  congr 1
  exact (LinearMap.congr_fun (hl i) ⟨X, hX⟩).symm

open Expand in
/-- At a fixed pair the remainder holds for all densities near the points. -/
theorem at_pair {n m : ℕ} (S : T.ShortDistance n m) {V W : T.L} (hV : V ∈ T.dim n)
    (hW : W ∈ T.dim m) (v w : T.U.smooth) (κ : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, (x, y) ∈ Shape κ (S.r₀ κ) →
      x 0 = 0 → y 0 = 0 → ∀ s > 0, ∃ η > 0, ∀ f g e, Near x η f → Near y η g → Near 0 η e →
        ‖err S V W v w x y f g e‖ ≤ B * dist x y ^ S.δ + s := by
  obtain ⟨C, hC⟩ := S.remainder κ V hV W hW
  refine ⟨|C| * ‖(T.U.energy S.weight w : T.H)‖ * ‖(T.U.energy S.weight v : T.H)‖, by positivity,
    fun x y p x0 y0 s hs => ?_⟩
  by_contra! con
  choose f g e hf hg he bad using fun j : ℕ => con (1 / ((j : ℝ) + 1)) (by positivity)
  obtain ⟨j, hj⟩ := (hC x y p x0 y0 f g e hf hg he v w s hs).exists
  refine absurd (hj.trans ?_) (not_le.mpr (bad j))
  have q0 : 0 ≤ dist x y ^ S.δ := Real.rpow_nonneg dist_nonneg _
  calc _ ≤ |C| * dist x y ^ S.δ * ‖(T.U.energy S.weight w : T.H)‖ *
        ‖(T.U.energy S.weight v : T.H)‖ + s := by gcongr; exact le_abs_self C
    _ = _ := by ring

open Expand in
/-- The remainder is uniform on compact sets of pairs. -/
theorem uniform (PF : Stmt.PointField) (h : Core T) {n m : ℕ} (S : T.ShortDistance n m) {V W : T.L}
    (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) (v w : T.U.smooth) (κ : ℝ) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ K : Set (E4 × E4), IsCompact K →
      (∀ p ∈ K, p ∈ Shape κ (S.r₀ κ) ∧ p.1 0 = 0 ∧ p.2 0 = 0) → ∀ s > 0, ∃ η > 0, ∀ p ∈ K,
        ∀ f g e, Near p.1 η f → Near p.2 η g → Near 0 η e →
          ‖err S V W v w p.1 p.2 f g e‖ ≤ B * dist p.1 p.2 ^ S.δ + s := by
  obtain ⟨B, B0, hB⟩ := at_pair S hV hW v w κ
  obtain ⟨d, b, l, -, hl⟩ := coords h S.order
  choose M M0 hM using fun i => field_near PF h (b i) w v
  refine ⟨B, B0, fun K hK sub s hs => ?_⟩
  have key : ∃ η > 0, ∀ p ∈ K, p ∈ K → ∀ f g e, Near p.1 η f → Near p.2 η g → Near 0 η e →
      ‖err S V W v w p.1 p.2 f g e‖ ≤ B * dist p.1 p.2 ^ S.δ + s := by
    refine hK.induction_on (p := fun K' => ∃ η > 0, ∀ p ∈ K', p ∈ K → ∀ f g e, Near p.1 η f →
      Near p.2 η g → Near 0 η e → ‖err S V W v w p.1 p.2 f g e‖ ≤ B * dist p.1 p.2 ^ S.δ + s)
      ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
    · rintro A A' q ⟨η, η0, H⟩
      exact ⟨η, η0, fun p hp => H p (q hp)⟩
    · rintro A A' ⟨η, η0, H⟩ ⟨η', η0', H'⟩
      refine ⟨min η η', lt_min η0 η0', fun p hp hpK f g e hf hg he => ?_⟩
      have m1 : ∀ {z f}, Near z (min η η') f → Near z η f := fun k => k.mono (by simp)
      have m2 : ∀ {z f}, Near z (min η η') f → Near z η' f := fun k => k.mono (by simp)
      rcases hp with hp | hp
      · exact H p hp hpK f g e (m1 hf) (m1 hg) (m1 he)
      · exact H' p hp hpK f g e (m2 hf) (m2 hg) (m2 he)
    · intro q hq
      obtain ⟨qS, q1, q2⟩ := sub q hq
      obtain ⟨η, η0, H⟩ := hB q.1 q.2 qS q1 q2 (s / 2) (by positivity)
      let F : E4 × E4 → ℝ := fun p => ‖S.c p.1 p.2 V W - S.c q.1 q.2 V W‖ * ‖⟪(w : T.H), (v : T.H)⟫_ℂ‖ +
        ∑ i, ‖l i (S.D p.1 p.2 V W) - l i (S.D q.1 q.2 V W)‖ * M i +
        (B * dist q.1 q.2 ^ S.δ - B * dist p.1 p.2 ^ S.δ)
      have Kc : K ⊆ Shape κ (S.r₀ κ) := fun p hp => (sub p hp).1
      have Fc : ContinuousWithinAt F K q := by
        have c1 := ((S.continuous κ V hV W hW 0).1 q qS).mono Kc
        have c2 := fun i => ((S.continuous κ V hV W hW (l i)).2 q qS).mono Kc
        have c3 : ContinuousWithinAt (fun p : E4 × E4 => dist p.1 p.2 ^ S.δ) K q :=
          ((continuous_fst.dist continuous_snd).rpow_const fun _ => Or.inr S.δ_pos.le).continuousWithinAt
        refine (((c1.sub continuousWithinAt_const).norm.mul continuousWithinAt_const).add
          ?_).add (continuousWithinAt_const.sub (continuousWithinAt_const.mul c3))
        exact tendsto_finset_sum _ fun i _ =>
          ((c2 i).sub continuousWithinAt_const).norm.mul continuousWithinAt_const
      have F0 : F q = 0 := by simp [F]
      have ev : ∀ᶠ p in 𝓝[K] q, F p < s / 2 := by
        have := Fc.tendsto.eventually_lt_const (show F q < s / 2 by rw [F0]; positivity)
        exact this
      have ev' : ∀ᶠ p in 𝓝[K] q, dist p q < min η 1 / 2 :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds q (by positivity))
      refine ⟨_, ev.and ev', min η 1 / 2, by positivity, fun p hp _ f g e hf hg he => ?_⟩
      obtain ⟨hF, hd⟩ := hp
      have d1 : dist p.1 q.1 ≤ dist p q := le_max_left _ _
      have d2 : dist p.2 q.2 ≤ dist p q := le_max_right _ _
      have mη := min_le_left η 1
      have m1 := min_le_right η 1
      have mp : 0 < min η 1 := by positivity
      have a := H f g e (hf.mono (by linarith)) (hg.mono (by linarith))
        (he.mono (by rw [dist_self]; linarith))
      have e1 : Near 0 1 e := he.mono (by rw [dist_self]; linarith)
      have dif : err S V W v w p.1 p.2 f g e = err S V W v w q.1 q.2 f g e -
          (S.c p.1 p.2 V W - S.c q.1 q.2 V W) * ⟪(w : T.H), (v : T.H)⟫_ℂ -
          ∑ i, (l i (S.D p.1 p.2 V W) - l i (S.D q.1 q.2 V W)) *
            ⟪(w : T.H), (T.field (b i) e v : T.H)⟫_ℂ := by
        have z : T.field (S.D p.1 p.2 V W) e v - T.field (S.D q.1 q.2 V W) e v =
            ∑ i, (l i (S.D p.1 p.2 V W) - l i (S.D q.1 q.2 V W)) • T.field (b i) e v := by
          conv_lhs => rw [hl _ (S.D_mem p.1 p.2 V hV W hW), hl _ (S.D_mem q.1 q.2 V hV W hW)]
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, sub_smul,
            Finset.sum_sub_distrib]
        have z' := congrArg (fun u : T.U.smooth => ⟪(w : T.H), (u : T.H)⟫_ℂ) z
        simp only [Submodule.coe_sub, inner_sub_right, Submodule.coe_sum, inner_sum, Submodule.coe_smul,
          inner_smul_right] at z'
        rw [← z']
        simp only [err, Submodule.coe_sub, inner_sub_right, Submodule.coe_smul, inner_smul_right]
        ring
      have n2 : ‖∑ i, (l i (S.D p.1 p.2 V W) - l i (S.D q.1 q.2 V W)) *
            ⟪(w : T.H), (T.field (b i) e v : T.H)⟫_ℂ‖ ≤
          ∑ i, ‖l i (S.D p.1 p.2 V W) - l i (S.D q.1 q.2 V W)‖ * M i := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hM i e e1) (norm_nonneg _)
      rw [dif]
      refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
        (add_le_add a (norm_mul _ _).le)) n2).trans ?_)
      simp only [F] at hF
      linarith
  obtain ⟨η, η0, H⟩ := key
  exact ⟨η, η0, fun p hp => H p hp hp⟩

/-! ## Integrals of labels and the fundamental theorem -/

open intervalIntegral in
theorem ftc {G G' Q : ℝ → ℂ} {P0 P1 : ℂ} {β γ : ℝ} (d : ∀ t, HasDerivAt G (G' t) t) (c : Continuous G')
    (q : IntervalIntegrable Q MeasureTheory.volume 0 1) (h0 : ‖G 0 - P0‖ ≤ β) (h1 : ‖G 1 - P1‖ ≤ β)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖G' t - Q t‖ ≤ γ) : ‖P1 - P0 - ∫ t in (0 : ℝ)..1, Q t‖ ≤ 2 * β + γ := by
  have i := integral_eq_sub_of_hasDerivAt (fun t _ => d t) (c.intervalIntegrable 0 1)
  have e : P1 - P0 - ∫ t in (0 : ℝ)..1, Q t =
      (∫ t in (0 : ℝ)..1, (G' t - Q t)) - (G 1 - P1) + (G 0 - P0) := by
    rw [integral_sub (c.intervalIntegrable 0 1) q, i]; ring
  have k : ‖∫ t in (0 : ℝ)..1, (G' t - Q t)‖ ≤ γ * |1 - 0| :=
    norm_integral_le_of_norm_le_const fun t ht => h t (by
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact ⟨ht.1.le, ht.2⟩)
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add_right (norm_sub_le _ _) _).trans ?_)
  rw [sub_zero, abs_one, mul_one] at k
  linarith

variable {T : Theory}

/-- A curve of labels of bounded dimension has an integral. -/
theorem label_integral (h : Core T) (N : ℕ) (A : ℝ → T.L) (hA : ∀ t, A t ∈ T.dim N)
    (int : ∀ l : T.L →ₗ[ℂ] ℂ, IntervalIntegrable (fun t => l (A t)) MeasureTheory.volume 0 1) :
    ∃ Z ∈ T.dim N, ∀ l : T.L →ₗ[ℂ] ℂ, l Z = ∫ t in (0 : ℝ)..1, l (A t) := by
  obtain ⟨d, b, l, hb, hl⟩ := coords h N
  refine ⟨∑ i, (∫ t in (0 : ℝ)..1, l i (A t)) • b i,
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hb i), fun k => ?_⟩
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, ← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finset_sum fun i _ => (int (l i)).mul_const _]
  refine intervalIntegral.integral_congr fun t _ => ?_
  change ∑ i, l i (A t) * k (b i) = k (A t)
  conv_rhs => rw [hl _ (hA t), map_sum]
  simp only [map_smul, smul_eq_mul]

/-! ## The curves -/

/-- the hypotheses on the two curves -/
structure Cur (κ r ρ : ℝ) (x y : ℝ → E4) : Prop where
  cx : ContDiff ℝ 1 x
  cy : ContDiff ℝ 1 y
  zero : ∀ t, x t 0 = 0 ∧ y t 0 = 0
  on : ∀ t ∈ Set.Icc (0 : ℝ) 1, (x t, y t) ∈ Shape κ r ∧ dist (x t) (y t) ≤ ρ ∧
        ‖deriv x t‖ ≤ 1 ∧ ‖deriv y t‖ ≤ 1

theorem deriv_zero {x : ℝ → E4} (cx : ContDiff ℝ 1 x) (z : ∀ t, x t 0 = 0) (t : ℝ) :
    HasDerivAt x (deriv x t) t ∧ deriv x t 0 = 0 := by
  have a : HasDerivAt x (deriv x t) t := (cx.differentiable (by simp) t).hasDerivAt
  refine ⟨a, ?_⟩
  have b := (EuclideanSpace.proj (0 : Fin 4) : E4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t a
  have c : (fun t => (EuclideanSpace.proj (0 : Fin 4) : E4 →L[ℝ] ℝ) (x t)) = fun _ => 0 := funext z
  have b' : HasDerivAt (fun t => (EuclideanSpace.proj (0 : Fin 4) : E4 →L[ℝ] ℝ) (x t)) (deriv x t 0) t := b
  rw [c] at b'
  exact b'.unique (hasDerivAt_const t 0)

theorem deriv_cont {x : ℝ → E4} (cx : ContDiff ℝ 1 x) (μ : Fin 4) :
    Continuous fun t => (deriv x t μ : ℂ) :=
  continuous_ofReal.comp ((EuclideanSpace.proj μ : E4 →L[ℝ] ℝ).continuous.comp
    (cx.continuous_deriv (by simp)))

variable {n m : ℕ} (S : T.ShortDistance n m) (S₁ : T.ShortDistance (n + 2) m)
  (S₂ : T.ShortDistance n (m + 2)) (V W : T.L)

/-- the velocity of the operator coefficient -/
def vel (x y : ℝ → E4) (t : ℝ) : T.L :=
  ∑ μ, ((deriv x t μ : ℂ) • S₁.D (x t) (y t) (T.der μ V) W +
    (deriv y t μ : ℂ) • S₂.D (x t) (y t) V (T.der μ W))

/-- the velocity of the number coefficient -/
def velc (x y : ℝ → E4) (t : ℝ) : ℂ :=
  ∑ μ, ((deriv x t μ : ℂ) * S₁.c (x t) (y t) (T.der μ V) W +
    (deriv y t μ : ℂ) * S₂.c (x t) (y t) V (T.der μ W))

theorem on_curve {κ r ρ : ℝ} {x y : ℝ → E4} (H : Cur κ r ρ x y) {r' : ℝ} (hr : r ≤ r')
    {F : E4 × E4 → ℂ} (hF : ContinuousOn F (Shape κ r')) :
    ContinuousOn (fun t => F (x t, y t)) (Set.Icc 0 1) :=
  hF.comp (H.cx.continuous.prodMk H.cy.continuous).continuousOn fun t ht =>
    ⟨(H.on t ht).1.1, (H.on t ht).1.2.1.trans hr, (H.on t ht).1.2.2⟩

theorem vel_int {κ r ρ : ℝ} {x y : ℝ → E4} (h : Core T) (H : Cur κ r ρ x y) (r1 : r ≤ S₁.r₀ κ)
    (r2 : r ≤ S₂.r₀ κ) (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) :
    (∀ l : T.L →ₗ[ℂ] ℂ, IntervalIntegrable (fun t => l (vel S₁ S₂ V W x y t)) MeasureTheory.volume 0 1) ∧
      IntervalIntegrable (velc S₁ S₂ V W x y) MeasureTheory.volume 0 1 := by
  constructor
  · intro l
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    simp only [vel, map_sum, map_add, map_smul, smul_eq_mul]
    refine continuousOn_finset_sum _ fun μ _ => ContinuousOn.add ?_ ?_
    · exact (deriv_cont H.cx μ).continuousOn.mul
        (on_curve H r1 (S₁.continuous κ _ (h.der_dim μ n V hV) W hW l).2)
    · exact (deriv_cont H.cy μ).continuousOn.mul
        (on_curve H r2 (S₂.continuous κ V hV _ (h.der_dim μ m W hW) l).2)
  · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    refine continuousOn_finset_sum _ fun μ _ => ContinuousOn.add ?_ ?_
    · exact (deriv_cont H.cx μ).continuousOn.mul
        (on_curve H r1 (S₁.continuous κ _ (h.der_dim μ n V hV) W hW 0).1)
    · exact (deriv_cont H.cy μ).continuousOn.mul
        (on_curve H r2 (S₂.continuous κ V hV _ (h.der_dim μ m W hW) 0).1)

/-- a matrix element of a smeared field, as a function of the label -/
def mat (w v : T.U.smooth) (e : Test) : T.L →ₗ[ℂ] ℂ where
  toFun X := ⟪(w : T.H), (T.field X e v : T.H)⟫_ℂ
  map_add' X Y := by simp
  map_smul' c X := by simp

theorem err_eq {n m : ℕ} (S : T.ShortDistance n m) (V W : T.L) (v w : T.U.smooth) (x y : E4)
    (f g e : Test) : Expand.err S V W v w x y (Deriv.tr x f) (Deriv.tr y g) e =
      two V W w v f g x y - (S.c x y V W * ⟪(w : T.H), (v : T.H)⟫_ℂ + mat w v e (S.D x y V W)) := by
  simp only [Expand.err, two, mat, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sub, inner_sub_right,
    Submodule.coe_smul, inner_smul_right]
  ring

/-- The matrix elements of the change of the coefficients along the curves are small. -/
theorem forms (PF : Stmt.PointField) (h : Core T) (hV : V ∈ T.dim n) (hW : W ∈ T.dim m)
    (κ δ r : ℝ) (δ0 : δ ≤ S.δ) (δ1 : δ ≤ S₁.δ) (δ2 : δ ≤ S₂.δ) (dp : 0 < δ) (r0 : r ≤ S.r₀ κ)
    (r1 : r ≤ S₁.r₀ κ) (r2 : r ≤ S₂.r₀ κ) (rone : r ≤ 1) (v w : T.U.smooth) :
    ∃ B : ℝ, ∀ ρ x y, Cur κ r ρ x y → ∀ s > 0, ∃ η > 0, ∀ e, Near 0 η e →
      ‖(S.c (x 1) (y 1) V W * ⟪(w : T.H), (v : T.H)⟫_ℂ + mat w v e (S.D (x 1) (y 1) V W)) -
        (S.c (x 0) (y 0) V W * ⟪(w : T.H), (v : T.H)⟫_ℂ + mat w v e (S.D (x 0) (y 0) V W)) -
        ∫ t in (0 : ℝ)..1, (velc S₁ S₂ V W x y t * ⟪(w : T.H), (v : T.H)⟫_ℂ +
          mat w v e (vel S₁ S₂ V W x y t))‖ ≤ B * ρ ^ δ + s := by
  obtain ⟨B, B0, hB⟩ := uniform PF h S hV hW v w κ
  choose B₁ B₁0 hB₁ using fun μ => uniform PF h S₁ (h.der_dim μ n V hV) hW v w κ
  choose B₂ B₂0 hB₂ using fun μ => uniform PF h S₂ hV (h.der_dim μ m W hW) v w κ
  refine ⟨2 * B + ∑ μ, (B₁ μ + B₂ μ), fun ρ x y H s hs => ?_⟩
  let K : Set (E4 × E4) := (fun t => (x t, y t)) '' Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image (H.cx.continuous.prodMk H.cy.continuous)
  have sub (r' : ℝ) (hr : r ≤ r') : ∀ p ∈ K, p ∈ Shape κ r' ∧ p.1 0 = 0 ∧ p.2 0 = 0 := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨(H.on t ht).1.1, (H.on t ht).1.2.1.trans hr, (H.on t ht).1.2.2⟩, H.zero t⟩
  have s' : 0 < s / 10 := by positivity
  obtain ⟨η, η0, hη⟩ := hB K hK (sub _ r0) _ s'
  choose η₁ η₁0 hη₁ using fun μ => hB₁ μ K hK (sub _ r1) _ s'
  choose η₂ η₂0 hη₂ using fun μ => hB₂ μ K hK (sub _ r2) _ s'
  obtain ⟨ε, ε0, a0, a1, a2⟩ : ∃ ε > 0, ε ≤ η ∧ (∀ μ, ε ≤ η₁ μ) ∧ ∀ μ, ε ≤ η₂ μ := by
    refine ⟨min η (min (Finset.univ.inf' Finset.univ_nonempty η₁)
      (Finset.univ.inf' Finset.univ_nonempty η₂)), lt_min η0 (lt_min ?_ ?_), min_le_left _ _,
      fun μ => ?_, fun μ => ?_⟩
    · exact (Finset.lt_inf'_iff _).mpr fun μ _ => η₁0 μ
    · exact (Finset.lt_inf'_iff _).mpr fun μ _ => η₂0 μ
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ μ)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ μ)))
  refine ⟨ε, ε0, fun e he => ?_⟩
  obtain ⟨u, hu⟩ := exists_shrinks 0
  obtain ⟨J, hJ⟩ := exists_nat_one_div_lt ε0
  have hf : Near 0 ε (u J) := ⟨(hu J).1, (hu J).2.1, (hu J).2.2.trans (Metric.closedBall_subset_closedBall hJ.le)⟩
  have up {z : E4} {η : ℝ} {f : Test} (k : ε ≤ η) (hf : Near z ε f) : Near z η f :=
    hf.mono (by rw [dist_self]; linarith)
  have pw (δ' : ℝ) (hδ : δ ≤ δ') (B : ℝ) (B0 : 0 ≤ B) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      B * dist (x t) (y t) ^ δ' ≤ B * ρ ^ δ := by
    have d0 : 0 < dist (x t) (y t) := dist_pos.mpr (H.on t ht).1.1
    refine mul_le_mul_of_nonneg_left ?_ B0
    exact (Real.rpow_le_rpow_of_exponent_ge d0 ((H.on t ht).1.2.1.trans rone) hδ).trans
      (Real.rpow_le_rpow d0.le (H.on t ht).2.1 dp.le)
  have E0 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) := (hη (x t, y t) ⟨t, ht, rfl⟩ _ _ e
    (up a0 (hf.tr (x t))) (up a0 (hf.tr (y t))) (up a0 he)).trans
    (add_le_add_right (pw _ δ0 B B0 t ht) (s / 10))
  have E1 (μ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) := (hη₁ μ (x t, y t) ⟨t, ht, rfl⟩ _ _ e
    (up (a1 μ) (hf.tr (x t))) (up (a1 μ) (hf.tr (y t))) (up (a1 μ) he)).trans
    (add_le_add_right (pw _ δ1 _ (B₁0 μ) t ht) (s / 10))
  have E2 (μ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) := (hη₂ μ (x t, y t) ⟨t, ht, rfl⟩ _ _ e
    (up (a2 μ) (hf.tr (x t))) (up (a2 μ) (hf.tr (y t))) (up (a2 μ) he)).trans
    (add_le_add_right (pw _ δ2 _ (B₂0 μ) t ht) (s / 10))
  simp only [err_eq] at E0 E1 E2
  obtain ⟨i1, i2⟩ := vel_int S₁ S₂ V W h H r1 r2 hV hW
  have F := ftc (G := fun t => two V W w v (u J) (u J) (x t) (y t))
    (Q := fun t => velc S₁ S₂ V W x y t * ⟪(w : T.H), (v : T.H)⟫_ℂ + mat w v e (vel S₁ S₂ V W x y t))
    (γ := ∑ μ, ((B₁ μ * ρ ^ δ + s / 10) + (B₂ μ * ρ ^ δ + s / 10)))
    (fun t => two_deriv h V W w v (u J) (u J) (deriv_zero H.cx (fun t => (H.zero t).1) t).1
      (deriv_zero H.cy (fun t => (H.zero t).2) t).1 (deriv_zero H.cx (fun t => (H.zero t).1) t).2
      (deriv_zero H.cy (fun t => (H.zero t).2) t).2)
    (continuous_finset_sum _ fun μ _ =>
      ((deriv_cont H.cx μ).mul (two_cont h _ _ w v _ _ H.cx.continuous H.cy.continuous)).add
      ((deriv_cont H.cy μ).mul (two_cont h _ _ w v _ _ H.cx.continuous H.cy.continuous)))
    ((i2.mul_const _).add (i1 _)) (E0 0 (by simp)) (E0 1 (by simp)) (fun t ht => by
      have q : velc S₁ S₂ V W x y t * ⟪(w : T.H), (v : T.H)⟫_ℂ + mat w v e (vel S₁ S₂ V W x y t) =
          ∑ μ, ((deriv x t μ : ℂ) * (S₁.c (x t) (y t) (T.der μ V) W * ⟪(w : T.H), (v : T.H)⟫_ℂ +
            mat w v e (S₁.D (x t) (y t) (T.der μ V) W)) +
            (deriv y t μ : ℂ) * (S₂.c (x t) (y t) V (T.der μ W) * ⟪(w : T.H), (v : T.H)⟫_ℂ +
            mat w v e (S₂.D (x t) (y t) V (T.der μ W)))) := by
        simp only [velc, vel, map_sum, map_add, map_smul, smul_eq_mul, Finset.sum_mul,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun μ _ => by ring
      beta_reduce
      rw [q, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
      rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_real]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          ((PiLp.norm_apply_le _ μ).trans (H.on t ht).2.2.1)).trans (E1 μ t ht)
      · rw [norm_mul, norm_real]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          ((PiLp.norm_apply_le _ μ).trans (H.on t ht).2.2.2)).trans (E2 μ t ht))
  refine F.trans (le_of_eq ?_)
  simp only [Fin.sum_univ_four]
  ring

end GoT.ExpansionMotion

open GoT GoT.Theory GoT.ExpansionMotion in
theorem GoT.Proof.ExpansionMotion : GoT.Stmt.Separation → GoT.Stmt.FieldTranslation →
    GoT.Stmt.EnergyDense → GoT.Stmt.PointField → GoT.Stmt.ExpansionMotion := by
  intro Sep _ _ PF T h n m V hV W hW S S₁ S₂ κ ℓ hℓ
  let δ := min S.δ (min S₁.δ S₂.δ)
  let r := min (min (S.r₀ κ) (min (S₁.r₀ κ) (S₂.r₀ κ))) 1
  have dp : 0 < δ := lt_min S.δ_pos (lt_min S₁.δ_pos S₂.δ_pos)
  have rp : 0 < r := lt_min (lt_min (S.r₀_pos κ) (lt_min (S₁.r₀_pos κ) (S₂.r₀_pos κ))) one_pos
  have r0 : r ≤ S.r₀ κ := (min_le_left _ _).trans (min_le_left _ _)
  have r1 : r ≤ S₁.r₀ κ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have r2 : r ≤ S₂.r₀ κ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let N := max S.order (max S₁.order S₂.order)
  let ι := {p : ℝ × (ℝ → E4) × (ℝ → E4) // Cur κ r p.1 p.2.1 p.2.2}
  have vm (p : ι) (t : ℝ) : vel S₁ S₂ V W p.1.2.1 p.1.2.2 t ∈ T.dim N :=
    Submodule.sum_mem _ fun μ _ => add_mem
      (Submodule.smul_mem _ _ (h.dim_mono ((le_max_left _ _).trans (le_max_right _ _))
        (S₁.D_mem _ _ _ (h.der_dim μ n V hV) W hW)))
      (Submodule.smul_mem _ _ (h.dim_mono ((le_max_right _ _).trans (le_max_right _ _))
        (S₂.D_mem _ _ V hV _ (h.der_dim μ m W hW))))
  choose Y hY iY using fun p : ι => label_integral h N _ (vm p) (vel_int S₁ S₂ V W h p.2 r1 r2 hV hW).1
  have hρ (p : ι) : 0 ≤ p.1.1 := dist_nonneg.trans (p.2.on 0 (by simp)).2.1
  obtain ⟨C, hC⟩ := Expand.bound_of_forms Sep h N ℓ hℓ
    (fun p : ι => S.D (p.1.2.1 1) (p.1.2.2 1) V W - S.D (p.1.2.1 0) (p.1.2.2 0) V W - Y p)
    (fun p => sub_mem (sub_mem (h.dim_mono (le_max_left _ _) (S.D_mem _ _ V hV W hW))
      (h.dim_mono (le_max_left _ _) (S.D_mem _ _ V hV W hW))) (hY p))
    (fun p => p.1.1 ^ δ) (fun p => Real.rpow_nonneg (hρ p) _)
    (fun p => S.c (p.1.2.1 1) (p.1.2.2 1) V W - S.c (p.1.2.1 0) (p.1.2.2 0) V W -
      ∫ t in (0 : ℝ)..1, velc S₁ S₂ V W p.1.2.1 p.1.2.2 t) fun v w => by
      obtain ⟨B, hB⟩ := forms S S₁ S₂ V W PF h hV hW κ δ r (min_le_left _ _)
        ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _)) dp r0 r1 r2
        (min_le_right _ _) v w
      refine ⟨B, fun p e he s hs => ?_⟩
      obtain ⟨η, η0, H⟩ := hB _ _ _ p.2 s hs
      obtain ⟨J, hJ⟩ := exists_nat_one_div_lt η0
      filter_upwards [eventually_ge_atTop J] with j hj
      have near : Near 0 η (e j) := ⟨(he j).1, (he j).2.1, (he j).2.2.trans
        (Metric.closedBall_subset_closedBall ((one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hj)).trans hJ.le))⟩
      refine (le_of_eq ?_).trans (H (e j) near)
      obtain ⟨i1, i2⟩ := vel_int S₁ S₂ V W h p.2 r1 r2 hV hW
      rw [intervalIntegral.integral_add (i2.mul_const _) (i1 _), intervalIntegral.integral_mul_const, ← iY]
      congr 1
      change ⟪(w : T.H), ((_ • v : T.U.smooth) : T.H) + (T.field _ (e j) v : T.H)⟫_ℂ = _
      rw [inner_add_right, Submodule.coe_smul, inner_smul_right]
      change _ + mat w v (e j) _ = _
      rw [map_sub, map_sub]
      ring
  refine ⟨C, δ, r, dp, rp, fun x y cx cy z ρ on => ?_⟩
  have := hC ⟨(ρ, x, y), ⟨cx, cy, z, on⟩⟩
  rw [map_sub, map_sub, iY] at this
  simpa only [vel, map_sum, map_add, map_smul, smul_eq_mul] using this
