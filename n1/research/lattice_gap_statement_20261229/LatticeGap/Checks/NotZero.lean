import LatticeGap.Final
import LatticeGap.Checks.Tube
import LatticeGap.Checks.Excited
import LatticeGap.Checks.Null

/-!
Lattice fields that are identically zero have no limit with good theories.

`num_pos` is reflection positivity of the Euclidean two-point function in one theory. So an average that
is zero is zero in almost every theory, and then all fields annihilate the vacuum (`st_zero`).
-/

noncomputable section

open scoped ContDiff ComplexConjugate InnerProductSpace Topology
open MeasureTheory Filter Complex Set GoT

namespace LatticeGap
namespace Zero

/-! ## The operators `exp (i z H)` for `Im z ≥ 0` -/

section Operators

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {U : PoincareRep H}
  (K : U.Calculus)

/-- The symbol `exp (i z p⁰)`. The spectrum has `p⁰ ≥ 0`. -/
def dec (z : ℂ) (p : E4) : ℂ := if 0 ≤ p 0 then cexp (I * z * (p 0 : ℂ)) else 0

theorem dec_norm {z : ℂ} (hz : 0 ≤ z.im) (p : E4) : ‖dec z p‖ ≤ 1 := by
  unfold dec
  split_ifs with h
  · rw [Complex.norm_exp, Real.exp_le_one_iff]
    simp only [mul_re, I_re, I_im, ofReal_re, ofReal_im, mul_im]
    nlinarith [mul_nonneg hz h]
  · simp

theorem dec_bdd {z : ℂ} (hz : 0 ≤ z.im) : BddSymbol (dec z) :=
  ⟨Measurable.ite (measurableSet_le measurable_const (by fun_prop)) (by fun_prop) measurable_const,
    1, dec_norm hz⟩

theorem dec_mul (z w : ℂ) (p : E4) : dec z p * dec w p = dec (z + w) p := by
  unfold dec
  split_ifs
  · rw [← Complex.exp_add]; ring_nf
  · simp

theorem dec_conj (z : ℂ) (p : E4) : conj (dec z p) = dec (-conj z) p := by
  unfold dec
  split_ifs
  · rw [← Complex.exp_conj]; simp
  · simp

/-- `exp (i z H)`. -/
def op (z : ℂ) : H →L[ℂ] H := K.read (dec z)

theorem op_op {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) (v : H) :
    op K z (op K w v) = op K (z + w) v := by
  have := K.mul _ _ (dec_bdd hz) (dec_bdd hw)
  simp only [dec_mul] at this
  exact (congrArg (fun X : H →L[ℂ] H => X v) this).symm

theorem op_star {z : ℂ} (hz : 0 ≤ z.im) (v w : H) :
    ⟪op K z v, w⟫_ℂ = ⟪v, op K (-conj z) w⟫_ℂ := by
  have := K.star _ (dec_bdd hz) v w
  simp only [dec_conj] at this
  exact this

theorem op_trans {z : ℂ} (hz : 0 ≤ z.im) (x : E4) (v : H) :
    op K z (U.trans x v) = U.trans x (op K z v) := by
  have a := K.mul _ _ (dec_bdd hz) (CalculusLaws.character_bdd x)
  have b := K.mul _ _ (CalculusLaws.character_bdd x) (dec_bdd hz)
  simp only [mul_comm (character x _)] at b
  have := congrArg (fun X : H →L[ℂ] H => X v) (a.symm.trans b)
  simpa only [ContinuousLinearMap.mul_apply, K.trans] using this

theorem op_norm {z : ℂ} (hz : 0 ≤ z.im) (v : H) : ‖op K z v‖ ≤ ‖v‖ := by
  simpa using (op K z).le_of_opNorm_le (K.bound _ (dec_bdd hz) 1 (dec_norm hz)) v

theorem ae_pos (v : H) : ∀ᵐ p ∂K.μ v, 0 ≤ p 0 := by
  have : ∀ᵐ p ∂K.μ v, p ∈ forwardCone := by rw [ae_iff]; exact K.support v
  exact this.mono fun p hp => hp.1

theorem op_real (s : ℝ) (v : H) : op K s v = U.trans (EuclideanSpace.single 0 s) v := by
  have h0 : (0 : ℝ) ≤ (s : ℂ).im := by simp
  have b := CalculusLaws.character_bdd (EuclideanSpace.single 0 s)
  have m := K.smul (-1) _ b
  have a := K.add _ _ (dec_bdd h0)
    (CalculusLaws.mul_bdd (CalculusLaws.const_bdd (-1)) b)
  have sq := K.square _ (CalculusLaws.add_bdd (dec_bdd h0)
    (CalculusLaws.mul_bdd (CalculusLaws.const_bdd (-1)) b)) v
  have z : ∫ p, ‖dec s p + -1 * character (EuclideanSpace.single 0 s) p‖ ^ 2 ∂K.μ v = 0 := by
    refine integral_eq_zero_of_ae ((ae_pos K v).mono fun p hp => ?_)
    have : dec s p = character (EuclideanSpace.single 0 s) p := by
      simp only [dec, hp, if_true, character]
      simp [Fin.succ_ne_zero, mul_assoc]
    simp [this]
  rw [z, a, m] at sq
  have := norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp sq)
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, K.trans, neg_smul, one_smul] at this
  exact add_neg_eq_zero.mp this

/-- Strong continuity up to the real axis. -/
theorem op_cont (v : H) : ContinuousOn (fun z => op K z v) {z | 0 ≤ z.im} := by
  intro z hz
  have hz : 0 ≤ z.im := hz
  haveI := K.finite v
  have e (w : ℂ) (hw : 0 ≤ w.im) :
      ‖op K w v - op K z v‖ ^ 2 = ∫ p, ‖dec w p + -1 * dec z p‖ ^ 2 ∂K.μ v := by
    have b := CalculusLaws.mul_bdd (CalculusLaws.const_bdd (-1)) (dec_bdd hz)
    rw [← K.square _ (CalculusLaws.add_bdd (dec_bdd hw) b) v, K.add _ _ (dec_bdd hw) b,
      K.smul _ _ (dec_bdd hz)]
    simp [op, sub_eq_add_neg]
  have t : Tendsto (fun w => ∫ p, ‖dec w p + -1 * dec z p‖ ^ 2 ∂K.μ v) (𝓝[{z | 0 ≤ z.im}] z)
      (𝓝 (∫ p, (0 : ℝ) ∂K.μ v)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 ^ 2) ?_ ?_
      (integrable_const _) (Eventually.of_forall fun p => ?_)
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact ((dec_bdd hw).1.add ((dec_bdd hz).1.const_mul _)).norm.pow_const 2 |>.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with w hw
      refine Eventually.of_forall fun p => ?_
      rw [norm_pow, norm_norm]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans ?_) 2
      have a := dec_norm hw p
      have b := dec_norm hz p
      rw [norm_mul, norm_neg, norm_one, one_mul]
      linarith
    · have : Continuous fun w => ‖dec w p + -1 * dec z p‖ ^ 2 := by
        unfold dec
        split_ifs <;> fun_prop
      have := (this.tendsto z).mono_left (nhdsWithin_le_nhds (s := {z | 0 ≤ z.im}))
      simpa using this
  rw [integral_zero] at t
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have := (Real.continuous_sqrt.tendsto 0).comp t
  rw [Real.sqrt_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  simp only [Function.comp, ← e w hw, Real.sqrt_sq (norm_nonneg _)]

theorem op_diag (v : H) : DifferentiableOn ℂ (fun z => ⟪v, op K z v⟫_ℂ) upper := by
  haveI := K.finite v
  let X : E4 → ℝ := fun p => p 0
  have e : ∀ z ∈ upper, ⟪v, op K z v⟫_ℂ = ProbabilityTheory.complexMGF X (K.μ v) (I * z) := by
    intro z hz
    rw [op, K.measure _ (dec_bdd (le_of_lt hz))]
    refine integral_congr_ae ((ae_pos K v).mono fun p hp => ?_)
    simp [dec, hp, X]
  have d := ProbabilityTheory.differentiableOn_complexMGF (X := X) (μ := K.μ v)
  refine (d.comp (g := ProbabilityTheory.complexMGF X (K.μ v)) (f := fun z => I * z)
    (by fun_prop) fun z hz => ?_).congr e
  have hz : 0 < z.im := hz
  refine mem_interior.mpr ⟨Iio 0, fun t ht => ?_, isOpen_Iio, by simpa using hz⟩
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
    ((ae_pos K v).mono fun p hp => ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt ht) hp

theorem op_diff (v w : H) : DifferentiableOn ℂ (fun z => ⟪v, op K z w⟫_ℂ) upper := by
  have e (z : ℂ) : ⟪v, op K z w⟫_ℂ = (⟪w + v, op K z (w + v)⟫_ℂ - ⟪w - v, op K z (w - v)⟫_ℂ
      + I * ⟪w + I • v, op K z (w + I • v)⟫_ℂ - I * ⟪w - I • v, op K z (w - I • v)⟫_ℂ) / 4 := by
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, conj_I]
    ring_nf
    simp only [I_sq]
    ring
  refine DifferentiableOn.congr ?_ fun z _ => e z
  exact ((((op_diag K _).sub (op_diag K _)).add ((op_diag K _).const_mul _)).sub
    ((op_diag K _).const_mul _)).div_const _

/-- The spatial part of a point. -/
def sp (y : E4) : E4 := y - EuclideanSpace.single 0 (y 0)

theorem sp_cont : Continuous sp := by
  have : Continuous fun y : E4 => (EuclideanSpace.single 0 (y 0) : E4) := by
    have : (fun y : E4 => (EuclideanSpace.single 0 (y 0) : E4)) =
        fun y => y 0 • (EuclideanSpace.single 0 (1 : ℝ) : E4) := by
      funext y; ext i; by_cases h : i = 0 <;> simp [h]
    rw [this]; fun_prop
  exact continuous_id.sub this

/-- The vector `exp (-|y₄| H) U(y) v`. -/
def vec (v : H) (y : E4) : H := op K ((|y 0| : ℝ) * I) (U.trans (sp y) v)

theorem abs_im (y : E4) : 0 ≤ (((|y 0| : ℝ) : ℂ) * I).im := by simp

theorem vec_cont (v : H) : Continuous (vec K v) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have a : Tendsto (fun x => op K ((|x 0| : ℝ) * I) (U.trans (sp y) v)) (𝓝 y) (𝓝 (vec K v y)) := by
    refine ((op_cont K (U.trans (sp y) v)) _ (abs_im y)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall abs_im⟩)
    exact Continuous.tendsto (f := fun x : E4 => ((|x 0| : ℝ) : ℂ) * I) (by fun_prop) y
  have b : Tendsto (fun x => op K ((|x 0| : ℝ) * I) (U.trans (sp x) v - U.trans (sp y) v)) (𝓝 y)
      (𝓝 0) := by
    refine squeeze_zero_norm (fun x => op_norm K (abs_im x) _) ?_
    have := ((U.trans_continuous v).comp sp_cont).sub (continuous_const (y := U.trans (sp y) v))
    simpa using (this.tendsto y).norm
  have := a.add b
  rw [add_zero] at this
  refine this.congr fun x => ?_
  simp [vec]

theorem vec_inner (v : H) (x y : E4) : ⟪vec K v x, vec K v y⟫_ℂ =
    ⟪v, op K ((|x 0| + |y 0| : ℝ) * I) (U.trans (sp y - sp x) v)⟫_ℂ := by
  have c : -conj ((|x 0| : ℝ) * I) = ((|x 0| : ℝ) : ℂ) * I := by simp
  have t (a b : H) : ⟪U.trans (sp x) a, b⟫_ℂ = ⟪a, U.trans (-sp x) b⟫_ℂ := by
    rw [← (U.trans (-sp x)).inner_map_map (U.trans (sp x) a), ← U.trans_add, neg_add_cancel,
      Move.trans_zero]
  rw [vec, vec, op_star K (abs_im x), c, op_op K (abs_im x) (abs_im y), t,
    ← op_trans K (by simp; positivity), ← U.trans_add, neg_add_eq_sub]
  push_cast; rw [add_mul]

end Operators

section

/-! ## Averages with two shrinking densities -/

theorem shr_norm {p : E4} {f : ℕ → Test} (h : ShrinksTo p f) (n : ℕ) : ∫ y, ‖f n y‖ = 1 := by
  obtain ⟨a, b, -⟩ := h n
  have e (y : E4) : ‖f n y‖ = (f n y).re := by
    have : f n y = ((f n y).re : ℂ) := Complex.ext rfl (by simp [(a y).2])
    rw [this, Complex.norm_real, Real.norm_of_nonneg (a y).1, Complex.ofReal_re]
  have := integral_re (𝕜 := ℂ) (μ := volume) (f n).integrable
  simp only [e]
  rw [b] at this
  simpa using this

theorem shr_near {p : E4} {f : ℕ → Test} (h : ShrinksTo p f) {n : ℕ} {y : E4} (hy : f n y ≠ 0) :
    dist y p ≤ 1 / (n + 1) := (h n).2.2 (subset_tsupport _ hy)

theorem two_int (f g : Test) : Integrable fun x : Fin 2 → E4 => f (x 0) * g (x 1) := by
  have := Integrable.fintype_prod (𝕜 := ℂ) (ι := Fin 2) (E := E4)
    (f := fun j => (![f, g] j : E4 → ℂ)) (fun j => (![f, g] j).integrable)
  simpa [Fin.prod_univ_two] using this

theorem two_prod (f g : E4 → ℂ) : ∫ x : Fin 2 → E4, f (x 0) * g (x 1) = (∫ y, f y) * ∫ y, g y := by
  have := integral_fintype_prod_eq_prod (𝕜 := ℂ) (ι := Fin 2) (E := fun _ => E4)
    (fun j => ![f, g] j)
  simpa [Fin.prod_univ_two] using this

theorem two_prod_real (f g : E4 → ℝ) :
    ∫ x : Fin 2 → E4, f (x 0) * g (x 1) = (∫ y, f y) * ∫ y, g y := by
  have := integral_fintype_prod_eq_prod (𝕜 := ℝ) (ι := Fin 2) (E := fun _ => E4)
    (fun j => ![f, g] j)
  simpa [Fin.prod_univ_two] using this

variable {p : E4} {f : ℕ → Test}

theorem avg_bound (h : ShrinksTo p f) {G : (Fin 2 → E4) → ℂ} {M : ℝ} {n : ℕ}
    (hM : ∀ x, (∀ j, dist (x j) p ≤ 1 / (n + 1)) → ‖G x‖ ≤ M) :
    ‖∫ x : Fin 2 → E4, G x * (f n (x 0) * f n (x 1))‖ ≤ M := by
  have i := ((two_int (f n) (f n)).norm).const_mul M
  refine (norm_integral_le_of_norm_le i (Eventually.of_forall fun x => ?_)).trans (le_of_eq ?_)
  · rw [norm_mul]
    by_cases z : f n (x 0) * f n (x 1) = 0
    · simp [z]
    · refine mul_le_mul_of_nonneg_right (hM x fun j => ?_) (norm_nonneg _)
      fin_cases j
      · exact shr_near h (left_ne_zero_of_mul z)
      · exact shr_near h (right_ne_zero_of_mul z)
  · rw [integral_const_mul]
    simp only [norm_mul]
    rw [two_prod_real (fun y => ‖f n y‖) (fun y => ‖f n y‖), shr_norm h n]; simp

theorem avg_lim (h : ShrinksTo p f) {G : (Fin 2 → E4) → ℂ} {S : Set (Fin 2 → E4)} (oS : IsOpen S)
    (hp : (fun _ => p) ∈ S) (hG : ContinuousOn G S) :
    Tendsto (fun n => ∫ x : Fin 2 → E4, G x * (f n (x 0) * f n (x 1))) atTop (𝓝 (G fun _ => p)) := by
  rw [Metric.tendsto_atTop]
  intro ε ε0
  obtain ⟨r, r0, hr⟩ := Metric.continuousAt_iff.mp (hG.continuousAt (oS.mem_nhds hp)) (ε / 2)
    (by positivity)
  obtain ⟨t, t0, ht⟩ := Metric.isOpen_iff.mp oS _ hp
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min r0 t0)
  refine ⟨N, fun n hn => ?_⟩
  have small : 1 / ((n : ℝ) + 1) < min r t :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN
  set B : Set (Fin 2 → E4) := Metric.closedBall (fun _ => p) (1 / ((n : ℝ) + 1)) with hB
  have BS : B ⊆ S := (Metric.closedBall_subset_ball (small.trans_le (min_le_right _ _))).trans ht
  have near (x : Fin 2 → E4) (z : f n (x 0) * f n (x 1) ≠ 0) : x ∈ B := by
    refine (dist_pi_le_iff (by positivity)).mpr fun j => ?_
    fin_cases j
    · exact shr_near h (left_ne_zero_of_mul z)
    · exact shr_near h (right_ne_zero_of_mul z)
  have i : Integrable fun x : Fin 2 → E4 => G x * (f n (x 0) * f n (x 1)) := by
    refine (integrableOn_iff_integrable_of_support_subset (s := B) fun x hx =>
      near x (right_ne_zero_of_mul hx)).mp ?_
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) ((hG.mono BS).mul ?_)
    exact (((f n).continuous.comp (continuous_apply 0)).mul
      ((f n).continuous.comp (continuous_apply 1))).continuousOn
  have d : (∫ x : Fin 2 → E4, G x * (f n (x 0) * f n (x 1))) - G (fun _ => p) =
      ∫ x : Fin 2 → E4, (G x - G fun _ => p) * (f n (x 0) * f n (x 1)) := by
    simp only [sub_mul]
    rw [integral_sub i ((two_int _ _).const_mul _), integral_const_mul, two_prod, (h n).2.1]
    simp
  rw [dist_eq_norm, d]
  refine (avg_bound h (M := ε / 2) fun x hx => ?_).trans_lt (by linarith)
  rw [← dist_eq_norm]
  refine (hr ?_).le
  exact ((dist_pi_le_iff (by positivity)).mpr hx).trans_lt (small.trans_le (min_le_left _ _))

/-! ## The function of two fields in the tube -/

theorem mem_shift {z : Fin 2 → Fin 4 → ℂ} (c : Fin 4 → ℂ) (hz : z ∈ tube 2) :
    (fun j => z j + c) ∈ tube 2 := by
  intro i j h
  simpa using hz i j h

theorem two_cont (f g : Test) : Continuous fun x : Fin 2 → E4 => f (x 0) * g (x 1) :=
  (f.continuous.comp (continuous_apply 0)).mul (g.continuous.comp (continuous_apply 1))

theorem two_supp {f g : Test} (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport fun x : Fin 2 → E4 => f (x 0) * g (x 1) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi fun j : Fin 2 => (show IsCompact (![tsupport f, tsupport g] j) by
      fin_cases j; exacts [hf.isCompact, hg.isCompact])) fun x hx j _ => ?_
  fin_cases j
  · exact subset_tsupport _ (left_ne_zero_of_mul hx)
  · exact subset_tsupport _ (right_ne_zero_of_mul hx)

/-- `h(x - y)`. -/
def mv (y : E4) (h : Test) : Test := h.compSubConstCLM ℂ y

theorem mv_apply (y : E4) (h : Test) (x : E4) : mv y h x = h (x - y) := rfl

theorem mv_supp (y : E4) {h : Test} (hh : HasCompactSupport h) : HasCompactSupport (mv y h) := by
  have : HasCompactSupport ((h : E4 → ℂ) ∘ (Homeomorph.subRight y)) := hh.comp_homeomorph _
  exact this

variable {T : Theory} (W : Wightman T) {V : Fin 2 → T.L} {F : (Fin 2 → Fin 4 → ℂ) → ℂ}
  (hF : Continues T V F)

theorem continues_two (hF : Continues T V F) {g h : Test} (cg : HasCompactSupport g)
    (ch : HasCompactSupport h) :
    Tendsto (fun ε : ℝ => ∫ x : Fin 2 → E4, F (pt x (ε * I)) * (g (x 0) * h (x 1))) (𝓝[>] 0)
      (𝓝 ⟪(T.Ω : T.H), (T.field (V 0) g (T.field (V 1) h T.Ω) : T.H)⟫_ℂ) := by
  have := hF.2 ![g, h] fun j => by fin_cases j; exacts [cg, ch]
  have e (x : Fin 2 → E4) (ε : ℝ) :
      (fun j μ => (x j μ : ℂ) + if μ = 0 then (ε * j.val : ℝ) * I else 0) = pt x (ε * I) := by
    funext j μ
    by_cases h : μ = 0
    · simp [pt, h]; ring
    · simp [pt, h]
  simp only [e, Fin.prod_univ_two] at this
  simpa using this

include W in
theorem field_mv (B : T.L) (y : E4) (h : Test) (v : T.U.smooth) :
    T.U.trans y (T.field B h v) =
      (T.field B (mv y h) ⟨T.U.trans y v, PoincareRep.trans_mem v.2 y⟩ : T.H) :=
  W.field_trans B y h (mv y h) (fun x => by simp [mv_apply]) v

include W in
theorem vac_mv (y : E4) : (⟨T.U.trans y (T.Ω : T.H), PoincareRep.trans_mem T.Ω.2 y⟩ : T.U.smooth) = T.Ω :=
  Subtype.ext (W.vacuum_trans y)

include W hF in
/-- `F` depends on the difference of the points: real shifts. -/
theorem inv_real (y : E4) {z : Fin 2 → Fin 4 → ℂ} (hz : z ∈ tube 2) :
    F (fun j => z j + fun μ => (y μ : ℂ)) = F z := by
  have a : Differentiable ℂ fun z : Fin 2 → Fin 4 → ℂ => fun j => z j + fun μ => (y μ : ℂ) := by
    fun_prop
  have dF' : DifferentiableOn ℂ (fun z => F (fun j => z j + fun μ => (y μ : ℂ))) (tube 2) :=
    hF.1.comp a.differentiableOn fun z hz => mem_shift _ hz
  have ci {G : (Fin 2 → Fin 4 → ℂ) → ℂ} (hG : DifferentiableOn ℂ G (tube 2)) {f g : Test}
      (cf : HasCompactSupport f) (cg : HasCompactSupport g) {ε : ℝ} (ε0 : 0 < ε) :
      Integrable fun x : Fin 2 → E4 => G (pt x (ε * I)) * (f (x 0) * g (x 1)) := by
    refine Continuous.integrable_of_hasCompactSupport (Continuous.mul ?_ (two_cont f g))
      (two_supp cf cg).mul_left
    exact hG.continuousOn.comp_continuous
      (pt_cont.comp (f := fun x : Fin 2 → E4 => (x, (ε * I : ℂ))) (by fun_prop)) fun x =>
      pt_mem x (by simpa [upper] using ε0)
  refine sub_eq_zero.mp (tube_unique (D := fun z => F (fun j => z j + fun μ => (y μ : ℂ)) - F z)
    (dF'.sub hF.1) (fun h hh => ?_) hz)
  have l1 := continues_two hF (mv_supp y (hh 0)) (mv_supp y (hh 1))
  have l2 := continues_two hF (hh 0) (hh 1)
  have e : ⟪(T.Ω : T.H), (T.field (V 0) (mv y (h 0)) (T.field (V 1) (mv y (h 1)) T.Ω) : T.H)⟫_ℂ =
      ⟪(T.Ω : T.H), (T.field (V 0) (h 0) (T.field (V 1) (h 1) T.Ω) : T.H)⟫_ℂ := by
    rw [← (T.U.trans y).inner_map_map (T.Ω : T.H) (T.field (V 0) (h 0) _ : T.H), W.vacuum_trans,
      field_mv W]
    congr 4
    refine Subtype.ext ?_
    change _ = T.U.trans y (T.field (V 1) (h 1) T.Ω : T.H)
    rw [field_mv W, vac_mv W]
  have := l1.sub l2
  rw [e, sub_self] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε ε0
  rw [← integral_add_right_eq_self _ (fun _ : Fin 2 => y),
    ← integral_sub ?_ (ci hF.1 (hh 0) (hh 1) ε0)]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Fin.prod_univ_two, mv_apply, Pi.add_apply, add_sub_cancel_right, sub_mul]
    congr 3
    funext j μ
    simp [pt]; ring
  · have := ci dF' (hh 0) (hh 1) ε0
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [mv_apply, Pi.add_apply, add_sub_cancel_right]
    congr 2
    funext j μ
    simp [pt]; ring

include W hF in
/-- Complex shifts in time and real shifts in space. -/
theorem inv (y : E4) (τ : ℂ) {z : Fin 2 → Fin 4 → ℂ} (hz : z ∈ tube 2) :
    F (fun j μ => z j μ + ((y μ : ℂ) + if μ = 0 then τ else 0)) = F z := by
  let l (τ : ℂ) : Fin 2 → Fin 4 → ℂ := fun j μ => z j μ + ((y μ : ℂ) + if μ = 0 then τ else 0)
  have ld : Differentiable ℂ l := by
    refine differentiable_pi.mpr fun j => differentiable_pi.mpr fun μ => ?_
    by_cases h : μ = 0
    · simp only [l, h, if_true]; fun_prop
    · simp only [l, h, if_false]; fun_prop
  have m (τ : ℂ) : l τ ∈ tube 2 := mem_shift (fun μ => (y μ : ℂ) + if μ = 0 then τ else 0) hz
  have d : Differentiable ℂ fun τ => F (l τ) := fun τ =>
    ((hF.1.differentiableAt (tube_open.mem_nhds (m τ))).comp τ (ld τ))
  have r (t : ℝ) : F (l t) = F z := by
    rw [← inv_real W hF (y + EuclideanSpace.single 0 t) hz]
    congr 1
    funext j μ
    by_cases h : μ = 0
    · subst h; simp [l]
    · simp [l, h]
  have t : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n h => ?_⟩
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    · have k : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact k.ne' (Complex.ofReal_eq_zero.mp h)
  have a : AnalyticOnNhd ℂ (fun τ => F (l τ)) univ :=
    (d.differentiableOn).analyticOnNhd isOpen_univ
  exact a.eqOn_of_preconnected_of_frequently_eq (g := fun _ => F z) (analyticOnNhd_const)
    isPreconnected_univ (mem_univ 0) (t.frequently (Frequently.of_forall fun n => r _)) (mem_univ τ)

end

section

variable {T : Theory} (W : Wightman T) (K : T.U.Calculus) {V : Fin 2 → T.L}
  {F : (Fin 2 → Fin 4 → ℂ) → ℂ} (hF : Continues T V F) (hs : V 0 = T.star (V 1))

/-- The vector `φ_{V₁}(h) Ω`. -/
def st (V : Fin 2 → T.L) (h : Test) : T.H := (T.field (V 1) h T.Ω : T.H)

include W in
theorem st_mv (y : E4) (h : Test) : st V (mv y h) = T.U.trans y (st V h) := by
  rw [st, st, field_mv W, vac_mv W]

include W hF hs in
/-- The function in the tube, with one complex time, as a matrix element of `exp (i w H)`. -/
theorem pair {g g' h : Test} (hg : ∀ x, g' x = conj (g x)) (cg : HasCompactSupport g')
    (ch : HasCompactSupport h) {w : ℂ} (hw : w ∈ upper) :
    ∫ x : Fin 2 → E4, F (pt x w) * (g' (x 0) * h (x 1)) = ⟪st V g, op K w (st V h)⟫_ℂ := by
  have Kc : ContinuousOn (fun p : (Fin 2 → E4) × ℂ => F (pt p.1 p.2)) (univ ×ˢ upper) :=
    hF.1.continuousOn.comp pt_cont.continuousOn fun p hp => pt_mem p.1 hp.2
  have Kd (x : Fin 2 → E4) : DifferentiableOn ℂ (fun w => F (pt x w)) upper :=
    hF.1.comp (pt_diff x).differentiableOn fun w hw => pt_mem x hw
  refine sub_eq_zero.mp (radial_unique (g := fun w =>
    (∫ x : Fin 2 → E4, F (pt x w) * (g' (x 0) * h (x 1))) - ⟪st V g, op K w (st V h)⟫_ℂ)
    (DifferentiableOn.sub (fun w hw => (holo_int volume upper_open (fun x w => F (pt x w)) Kc Kd _
      (two_cont g' h) (two_supp cg ch) hw).differentiableAt.differentiableWithinAt)
      (op_diff K _ _)) (fun s => ?_) hw)
  set y : E4 := EuclideanSpace.single 0 s
  have l1 := continues_two hF cg (mv_supp y ch)
  have e : ⟪(T.Ω : T.H), (T.field (V 0) g' (T.field (V 1) (mv y h) T.Ω) : T.H)⟫_ℂ =
      ⟪st V g, op K s (st V h)⟫_ℂ := by
    rw [op_real, ← st_mv W, ← inner_conj_symm (st V g)]
    have := W.field_star (V 1) g g' hg T.Ω (T.field (V 1) (mv y h) T.Ω)
    rw [st, st, this, inner_conj_symm, hs]
  rw [e] at l1
  have l2 : Tendsto (fun ε : ℝ => ⟪st V g, op K (s + ε * I) (st V h)⟫_ℂ) (𝓝[>] 0)
      (𝓝 ⟪st V g, op K s (st V h)⟫_ℂ) := by
    refine Tendsto.inner tendsto_const_nhds ?_
    refine ((op_cont K (st V h)) (s : ℂ) (by simp)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have : Continuous fun ε : ℝ => (s + ε * I : ℂ) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simpa using le_of_lt hε
  have := l1.sub l2
  rw [sub_self] at this
  refine this.congr fun ε => ?_
  congr 1
  let v (j : Fin 2) : E4 := if j = 0 then 0 else y
  rw [← integral_add_right_eq_self _ v]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, mv_apply, v, if_true, add_zero, one_ne_zero, if_false, add_sub_cancel_right]
  congr 2
  funext j μ
  by_cases hμ : μ = 0
  · subst hμ; fin_cases j <;> simp [pt, y]; ring
  · fin_cases j <;> simp [pt, y, hμ]

/-- `F` at the points `0` and `y + i s e₀`. -/
def ker (F : (Fin 2 → Fin 4 → ℂ) → ℂ) (s : ℝ) (y : E4) : ℂ := F (pt ![0, y] (s * I))

include W hF in
theorem ker_pt (x : Fin 2 → E4) {s : ℝ} (s0 : 0 < s) : F (pt x (s * I)) = ker F s (x 1 - x 0) := by
  refine Eq.trans ?_ (inv W hF (x 0) 0 (z := pt ![0, x 1 - x 0] (s * I))
    (pt_mem _ (by simpa [upper] using s0)))
  congr 1
  funext j μ
  fin_cases j <;> simp [pt]; ring

include W hF in
theorem ker_euclid (x : Fin 2 → E4) (h : x 0 0 < x 1 0) :
    F (euclid x) = ker F (x 1 0 - x 0 0) (sp (x 1) - sp (x 0)) := by
  refine Eq.trans ?_ (inv W hF (sp (x 0)) (x 0 0 * I)
    (z := pt ![0, sp (x 1) - sp (x 0)] ((x 1 0 - x 0 0 : ℝ) * I))
    (pt_mem _ (by simpa [upper] using h)))
  congr 1
  funext j μ
  by_cases hμ : μ = 0
  · subst hμ; fin_cases j <;> simp [pt, euclid, sp]; ring
  · fin_cases j <;> simp [pt, euclid, sp, hμ]

include hF in
theorem ker_cont : ContinuousOn (fun p : ℝ × E4 => ker F p.1 p.2) {p | 0 < p.1} := by
  refine hF.1.continuousOn.comp (f := fun p : ℝ × E4 => pt ![0, p.2] (p.1 * I)) ?_ fun p hp =>
    pt_mem _ (by simpa [upper] using hp)
  refine Continuous.continuousOn (pt_cont.comp (f := fun p : ℝ × E4 =>
    ((![0, p.2] : Fin 2 → E4), (p.1 * I : ℂ))) (Continuous.prodMk ?_ (by fun_prop)))
  refine continuous_pi fun j => ?_
  fin_cases j
  · exact continuous_const
  · exact continuous_snd

/-- Real test functions shrinking to the origin. -/
def e : ℕ → Test := (exists_shrinks 0).choose
theorem e_spec : ShrinksTo 0 e := (exists_shrinks 0).choose_spec

theorem shr_real {p : E4} {f : ℕ → Test} (h : ShrinksTo p f) (n : ℕ) (x : E4) :
    f n x = conj (f n x) := by
  refine (Complex.conj_eq_iff_im.mpr ((h n).1 x).2).symm

theorem shr_supp {p : E4} {f : ℕ → Test} (h : ShrinksTo p f) (n : ℕ) : HasCompactSupport (f n) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p (1 / (n + 1)))
    ((subset_tsupport _).trans (h n).2.2)

include W hF hs in
theorem approx_eq (n : ℕ) {s : ℝ} (s0 : 0 < s) (y : E4) :
    ⟪st V (e n), op K (s * I) (T.U.trans y (st V (e n)))⟫_ℂ =
      ∫ x : Fin 2 → E4, ker F s (x 1 + y - x 0) * (e n (x 0) * e n (x 1)) := by
  rw [← st_mv W, ← pair W K hF hs (shr_real e_spec n) (shr_supp e_spec n)
    (mv_supp y (shr_supp e_spec n)) (by simpa [upper] using s0)]
  rw [← integral_add_right_eq_self _ (fun j : Fin 2 => if j = 0 then 0 else y)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ker_pt W hF _ s0, Pi.add_apply, mv_apply, if_true, add_zero, one_ne_zero, if_false,
    add_sub_cancel_right]

include W hF hs in
theorem approx {s : ℝ} (s0 : 0 < s) (y : E4) :
    Tendsto (fun n => ⟪st V (e n), op K (s * I) (T.U.trans y (st V (e n)))⟫_ℂ) atTop
      (𝓝 (ker F s y)) := by
  simp only [approx_eq W K hF hs _ s0]
  have := avg_lim e_spec (G := fun x => ker F s (x 1 + y - x 0)) isOpen_univ (mem_univ _)
    ((ker_cont hF).comp (f := fun x : Fin 2 → E4 => (s, x 1 + y - x 0)) (by fun_prop) fun _ _ => s0)
  simpa using this

include W hF hs in
theorem approx_bound {C : Set (ℝ × E4)} (cC : IsCompact C) (hC : ∀ p ∈ C, 0 < p.1) :
    ∃ M, ∀ n, ∀ p ∈ C,
      ‖⟪st V (e n), op K (p.1 * I) (T.U.trans p.2 (st V (e n)))⟫_ℂ‖ ≤ M := by
  let B : Set E4 := Metric.closedBall 0 1
  have cB : IsCompact B := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := (cC.prod (cB.prod cB)).exists_bound_of_continuousOn
    (f := fun q : (ℝ × E4) × E4 × E4 => ker F q.1.1 (q.2.2 + q.1.2 - q.2.1))
    ((ker_cont hF).comp (f := fun q : (ℝ × E4) × E4 × E4 => (q.1.1, q.2.2 + q.1.2 - q.2.1))
      (by fun_prop) fun q hq => hC q.1 hq.1)
  refine ⟨M, fun n p hp => ?_⟩
  rw [approx_eq W K hF hs n (hC p hp)]
  refine avg_bound e_spec fun x hx => ?_
  have m (j) : x j ∈ B := Metric.mem_closedBall.mpr ((hx j).trans
    ((div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])))
  exact hM (p, x 0, x 1) ⟨hp, m 0, m 1⟩

/-! ## Reflection positivity -/

/-- Time reflection. -/
def refl : E4 ≃ₗᵢ[ℝ] E4 := LinearIsometryEquiv.piLpCongrRight 2 fun μ : Fin 4 =>
  if μ = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem refl_apply (x : E4) (μ : Fin 4) : refl x μ = if μ = 0 then -x μ else x μ := by
  simp only [refl, LinearIsometryEquiv.piLpCongrRight_apply]
  by_cases h : μ = 0
  · subst h; simp
  · simp [h]

theorem refl_refl (x : E4) : refl (refl x) = x := by
  ext μ; simp only [refl_apply]; split_ifs <;> ring

theorem sp_refl (x : E4) : sp (refl x) = sp x := by
  ext μ
  by_cases h : μ = 0
  · subst h; simp [sp]
  · simp [sp, refl_apply, h]

/-- The reflected test function. -/
def rf (f : Test) : Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ refl.toContinuousLinearEquiv f

theorem rf_apply (f : Test) (x : E4) : rf f x = f (refl x) := rfl

theorem rf_supp {f : Test} {x : E4} (hx : x ∈ tsupport (rf f)) : refl x ∈ tsupport f := by
  have : tsupport (rf f) ⊆ refl ⁻¹' tsupport f :=
    closure_minimal (fun y hy => subset_tsupport f hy) ((isClosed_tsupport f).preimage refl.continuous)
  exact this hx

theorem rf_compact {f : Test} (hf : HasCompactSupport f) : HasCompactSupport (rf f) := by
  have : HasCompactSupport ((f : E4 → ℂ) ∘ refl.toHomeomorph) := hf.comp_homeomorph _
  exact this

theorem ordered {f : Test} (cf : HasCompactSupport f) (hf : ∀ x ∈ tsupport f, 0 < x 0) :
    TimeOrdered ![rf f, f] := by
  refine ⟨fun j => by fin_cases j; exacts [rf_compact cf, cf], fun i j hij x hx y hy => ?_⟩
  obtain rfl : i = 0 := by fin_cases i <;> fin_cases j <;> simp_all
  obtain rfl : j = 1 := by fin_cases j <;> simp_all
  have a := hf _ (rf_supp hx)
  have b := hf _ hy
  rw [refl_apply, if_pos rfl] at a
  linarith

/-- The Euclidean number of a test function and its reflection. -/
def num (F : (Fin 2 → Fin 4 → ℂ) → ℂ) (f : Test) : ℂ :=
  ∫ x : Fin 2 → E4, F (euclid x) * ∏ j, ![rf f, f] j (x j)

include W hF in
theorem num_eq {f : Test} (hf : ∀ x ∈ tsupport f, 0 < x 0) :
    num F f = ∫ x : Fin 2 → E4, ker F (x 0 0 + x 1 0) (sp (x 1) - sp (x 0)) * (f (x 0) * f (x 1)) := by
  let E : (Fin 2 → E4) ≃ᵐ (Fin 2 → E4) := MeasurableEquiv.piCongrRight fun j : Fin 2 =>
    if j = 0 then refl.toMeasurableEquiv else MeasurableEquiv.refl E4
  have hE : MeasurePreserving E volume volume := by
    refine volume_preserving_pi (f := fun j : Fin 2 =>
      ((if j = 0 then refl.toMeasurableEquiv else MeasurableEquiv.refl E4 : E4 ≃ᵐ E4) : E4 → E4))
      fun j => ?_
    by_cases h : j = 0 <;> simp only [h, if_true, if_false]
    · exact refl.measurePreserving
    · exact MeasurePreserving.id _
  have E0 (x) : E x 0 = refl (x 0) := rfl
  have E1 (x) : E x 1 = x 1 := rfl
  rw [num, ← hE.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, E0, E1, rf_apply, refl_refl]
  by_cases h : f (x 0) * f (x 1) = 0
  · simp [h]
  · have a := hf _ (subset_tsupport _ (left_ne_zero_of_mul h))
    have b := hf _ (subset_tsupport _ (right_ne_zero_of_mul h))
    rw [ker_euclid W hF _ (by rw [E0, E1, refl_apply, if_pos rfl]; linarith), E0, E1, sp_refl,
      refl_apply, if_pos rfl]
    congr 2; ring

theorem square {f : Test} (cf : HasCompactSupport f) (rl : ∀ x, f x = conj (f x)) (v : T.H) :
    ∫ x : Fin 2 → E4, ⟪vec K v (x 0), vec K v (x 1)⟫_ℂ * (f (x 0) * f (x 1)) =
      ((‖∫ y, f y • vec K v y‖ ^ 2 : ℝ) : ℂ) := by
  set u : E4 → T.H := fun y => f y • vec K v y with hu
  have uc : Continuous u := f.continuous.smul (vec_cont K _)
  have us : HasCompactSupport u := cf.smul_right
  have ui : Integrable u := uc.integrable_of_hasCompactSupport us
  have a : ∫ x : Fin 2 → E4, ⟪vec K v (x 0), vec K v (x 1)⟫_ℂ * (f (x 0) * f (x 1)) =
      ∫ x : Fin 2 → E4, ⟪u (x 0), u (x 1)⟫_ℂ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hu, inner_smul_left, inner_smul_right, ← rl]; ring
  have pi : Integrable (fun p : E4 × E4 => ⟪u p.1, u p.2⟫_ℂ) (volume.prod volume) := by
    refine (ui.norm.mul_prod ui.norm).mono' ?_ (Eventually.of_forall fun p => norm_inner_le_norm _ _)
    exact ((uc.comp continuous_fst).inner (uc.comp continuous_snd)).aestronglyMeasurable
  have b := (volume_preserving_finTwoArrow E4).integral_comp' (g := fun p => ⟪u p.1, u p.2⟫_ℂ)
  rw [a]
  refine b.trans ?_
  rw [Measure.volume_eq_prod, integral_prod _ pi]
  have c (x : E4) : ∫ y, ⟪u x, u y⟫_ℂ = ⟪u x, ∫ y, u y⟫_ℂ := integral_inner ui _
  simp only [c]
  have d : ∫ x, ⟪u x, ∫ y, u y⟫_ℂ = conj (∫ x, ⟪∫ y, u y, u x⟫_ℂ) := by
    rw [← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun x => (inner_conj_symm _ _).symm)
  rw [d, integral_inner ui, inner_conj_symm, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

include W hF hs K in
/-- Reflection positivity. -/
theorem num_pos {f : Test} (cf : HasCompactSupport f) (hf : ∀ x ∈ tsupport f, 0 < x 0)
    (rl : ∀ x, f x = conj (f x)) : 0 ≤ (num F f).re ∧ (num F f).im = 0 := by
  let v (n : ℕ) : T.H := st V (e n)
  have sq (n : ℕ) := square K cf rl (v n)
  have lim : Tendsto (fun n => ((‖∫ y, f y • vec K (v n) y‖ ^ 2 : ℝ) : ℂ)) atTop (𝓝 (num F f)) := by
    simp only [← sq]
    rw [num_eq W hF hf]
    have key (x : Fin 2 → E4) (h : f (x 0) * f (x 1) ≠ 0) :
        x 0 ∈ tsupport f ∧ x 1 ∈ tsupport f :=
      ⟨subset_tsupport _ (left_ne_zero_of_mul h), subset_tsupport _ (right_ne_zero_of_mul h)⟩
    let c (p : E4 × E4) : ℝ × E4 := (p.1 0 + p.2 0, sp p.2 - sp p.1)
    have cc : Continuous c := by
      have := sp_cont
      fun_prop
    obtain ⟨M, hM⟩ := approx_bound W K hF hs ((cf.isCompact.prod cf.isCompact).image cc) (by
      rintro _ ⟨p, hp, rfl⟩
      exact add_pos (hf _ hp.1) (hf _ hp.2))
    have form (n) (x : Fin 2 → E4) (h : f (x 0) * f (x 1) ≠ 0) :
        ⟪vec K (v n) (x 0), vec K (v n) (x 1)⟫_ℂ = ⟪v n, op K ((x 0 0 + x 1 0 : ℝ) * I)
          (T.U.trans (sp (x 1) - sp (x 0)) (v n))⟫_ℂ := by
      rw [vec_inner, abs_of_pos (hf _ (key x h).1), abs_of_pos (hf _ (key x h).2)]
    refine tendsto_integral_of_dominated_convergence (fun x => M * ‖f (x 0) * f (x 1)‖) (fun n => ?_)
      ((two_int f f).norm.const_mul M) (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · have := vec_cont K (v n)
      exact (((this.comp (continuous_apply 0)).inner (this.comp (continuous_apply 1))).mul
        (two_cont f f)).aestronglyMeasurable
    · by_cases h : f (x 0) * f (x 1) = 0
      · simp [h]
      · rw [norm_mul, form n x h]
        have := hM n (c (x 0, x 1)) (mem_image_of_mem c (key x h))
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    · by_cases h : f (x 0) * f (x 1) = 0
      · simp [h]
      · simp only [form _ x h]
        exact (approx W K hF hs (add_pos (hf _ (key x h).1) (hf _ (key x h).2)) _).mul_const _
  have re := (Complex.continuous_re.tendsto _).comp lim
  have im := (Complex.continuous_im.tendsto _).comp lim
  refine ⟨ge_of_tendsto' re fun n => ?_, tendsto_nhds_unique im ?_⟩
  · simp only [Function.comp, Complex.ofReal_re]; positivity
  · simp only [Function.comp_def, Complex.ofReal_im]; exact tendsto_const_nhds

/-! ## The countable family of tests -/

/-- The point at time `1 / (m + 1)`. -/
def q (m : ℕ) : E4 := EuclideanSpace.single 0 (1 / ((m : ℝ) + 1))

def bump (m n : ℕ) : Test := (exists_shrinks (q m)).choose (n + (m + 1))

theorem bump_spec (m : ℕ) : ShrinksTo (q m) (bump m) := by
  intro n
  obtain ⟨a, b, c⟩ := (exists_shrinks (q m)).choose_spec (n + (m + 1))
  refine ⟨a, b, c.trans (Metric.closedBall_subset_closedBall ?_)⟩
  refine one_div_le_one_div_of_le (by positivity) ?_
  push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem bump_pos (m n : ℕ) : ∀ x ∈ tsupport (bump m n), 0 < x 0 := by
  intro x hx
  have a := Metric.mem_closedBall.mp (((exists_shrinks (q m)).choose_spec (n + (m + 1))).2.2 hx)
  have b : |x 0 - q m 0| ≤ dist x (q m) := by
    rw [dist_eq_norm]; exact PiLp.norm_apply_le (x - q m) 0
  have c : q m 0 = 1 / ((m : ℝ) + 1) := by simp [q]
  have d : 1 / (((n + (m + 1) : ℕ) : ℝ) + 1) < 1 / ((m : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have := (abs_le.mp (b.trans a)).1
  rw [c] at this
  linarith

include W hF hs K in
/-- If the numbers of the family are zero, the field annihilates the vacuum. -/
theorem st_zero (z : ∀ m n, num F (bump m n) = 0) {h : Test} (ch : HasCompactSupport h) :
    st V h = 0 := by
  have k0 (m : ℕ) : ker F (2 * (1 / ((m : ℝ) + 1))) 0 = 0 := by
    have := avg_lim (bump_spec m) (G := fun x => ker F (x 0 0 + x 1 0) (sp (x 1) - sp (x 0)))
      (S := {x | 0 < x 0 0 + x 1 0}) (isOpen_lt continuous_const (by fun_prop))
      (by simp [q]; positivity) ((ker_cont hF).comp
        (f := fun x : Fin 2 → E4 => (x 0 0 + x 1 0, sp (x 1) - sp (x 0)))
        (by have := sp_cont; fun_prop) fun x hx => hx)
    simp only [← num_eq W hF (bump_pos m _), z] at this
    have := tendsto_nhds_unique this tendsto_const_nhds
    simpa [q, two_mul] using this
  have k1 (m : ℕ) (y : E4) : ker F (2 * (1 / ((m : ℝ) + 1))) y = 0 := by
    set t : ℝ := 1 / ((m : ℝ) + 1)
    have t0 : 0 < t := by positivity
    have i0 : 0 ≤ ((t : ℂ) * I).im := by simpa using t0.le
    have two : ((2 * t : ℝ) : ℂ) * I = t * I + t * I := by push_cast; ring
    have sp (a b : T.H) : ⟪a, op K ((2 * t : ℝ) * I) b⟫_ℂ = ⟪op K (t * I) a, op K (t * I) b⟫_ℂ := by
      rw [op_star K i0, two, ← op_op K i0 i0]; simp
    have l0 := (approx W K hF hs (mul_pos two_pos t0) 0).norm
    have l1 := (approx W K hF hs (mul_pos two_pos t0) y).norm
    rw [k0 m, norm_zero] at l0
    refine norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' l1 l0 fun n => ?_)
    rw [sp, sp, op_trans K i0, op_trans K i0, Move.trans_zero, inner_self_eq_norm_sq_to_K]
    refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [LinearIsometryEquiv.norm_map]
    simp [sq]
  -- the complex conjugate test function
  let h' : Test := (ch.comp_left (g := conj) (by simp)).toSchwartzMap
    (Complex.conjCLE.contDiff.comp h.smooth')
  have hh (x) : h' x = conj (h x) := rfl
  have ch' : HasCompactSupport h' := ch.comp_left (g := conj) (by simp)
  let s (m : ℕ) : ℝ := 2 * (1 / ((m : ℝ) + 1))
  have a (m : ℕ) : ⟪st V h, op K (s m * I) (st V h)⟫_ℂ = 0 := by
    have s0 : 0 < s m := by positivity
    rw [← pair W K hF hs hh ch' ch (by simpa [upper] using s0)]
    simp only [ker_pt W hF _ s0, s, k1, zero_mul, integral_zero]
  have l : Tendsto (fun m => ⟪st V h, op K (s m * I) (st V h)⟫_ℂ) atTop
      (𝓝 ⟪st V h, op K (0 : ℝ) (st V h)⟫_ℂ) := by
    refine Tendsto.inner tendsto_const_nhds (((op_cont K (st V h)) ((0 : ℝ) : ℂ) (by simp)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m => ?_⟩))
    · have c : Continuous fun r : ℝ => ((2 * r : ℝ) : ℂ) * I := by fun_prop
      have := (c.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [mul_zero, Complex.ofReal_zero, zero_mul] at this
    · have : 0 ≤ s m := by positivity
      simpa using this
  simp only [a] at l
  have := tendsto_nhds_unique l tendsto_const_nhds
  have o : (EuclideanSpace.single 0 (0 : ℝ) : E4) = 0 := by
    ext μ; by_cases h : μ = 0 <;> simp [h]
  rw [op_real, o, Move.trans_zero] at this
  exact inner_self_eq_zero.mp this

end

/-- Countably many labels span all labels. -/
theorem label_span : ∃ S : Set Label, S.Countable ∧ Submodule.span ℂ S = ⊤ := by
  have r0 : Module.rank ℂ Raw ≤ Cardinal.aleph0 := by
    rw [(FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Factor)).toLinearEquiv.rank_eq]
    change Module.rank ℂ (FreeMonoid Factor →₀ ℂ) ≤ _
    rw [rank_finsupp_self']
    haveI : Countable Letter := by
      let c : Letter → (List (Fin 4) × Fin 4 × Fin 4) ⊕ (List (Fin 4) × Fin 4)
        | .curv ds ρ σ => .inl (ds, ρ, σ)
        | .gluino ds α => .inr (ds, α)
      refine Function.Injective.countable (f := c) fun a b h => ?_
      cases a <;> cases b <;> simp_all [c]
    haveI : Countable (FreeMonoid Factor) := inferInstanceAs (Countable (List Factor))
    exact Cardinal.mk_le_aleph0
  have r1 : Module.rank ℂ Label ≤ Cardinal.aleph0 :=
    (Submodule.rank_le labels).trans ((rank_quotient_le classicalZero).trans r0)
  let b := Basis.ofVectorSpace ℂ Label
  refine ⟨range b, ?_, b.span_eq⟩
  have : Cardinal.mk (Basis.ofVectorSpaceIndex ℂ Label) ≤ Cardinal.aleph0 := by
    rw [b.mk_eq_rank'']; exact r1
  haveI := Cardinal.mk_le_aleph0_iff.mp this
  exact countable_range b

/-- Fields that annihilate the vacuum do not generate an excited vector. -/
theorem vacuum_kills {T : Theory} (W : Wightman T)
    (z : ∀ (B : T.L) (h : Test), HasCompactSupport h → T.field B h T.Ω = 0) (u : T.U.smooth)
    (hu : ⟪(T.Ω : T.H), (u : T.H)⟫_ℂ = 0) : u = 0 := by
  have loc : T.localVectors ≤ Submodule.span ℂ {T.Ω} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, hl, rfl⟩
    rcases l.eq_nil_or_concat with rfl | ⟨l, p, rfl⟩
    · simpa using Submodule.mem_span_singleton_self T.Ω
    · have := z p.1 p.2 (hl p (by simp))
      simp [this]
  refine Subtype.ext (norm_le_zero_iff.mp (le_of_forall_pos_lt_add fun s s0 => ?_))
  obtain ⟨w, hw, hs⟩ := W.cyclic u 0 s s0
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (loc hw)
  rw [PoincareRep.energy, pow_zero, Module.End.one_apply] at hs
  have a : ⟪(u : T.H), ((u - c • T.Ω : T.U.smooth) : T.H)⟫_ℂ = (‖(u : T.H)‖ : ℂ) ^ 2 := by
    rw [Submodule.coe_sub, Submodule.coe_smul, inner_sub_right, inner_smul_right,
      ← inner_conj_symm (u : T.H) (T.Ω : T.H), hu, inner_self_eq_norm_sq_to_K]
    simp
  have b := norm_inner_le_norm (𝕜 := ℂ) (u : T.H) ((u - c • T.Ω : T.U.smooth) : T.H)
  rw [a, norm_pow, Complex.norm_real, norm_norm] at b
  rw [zero_add]
  rcases (norm_nonneg (u : T.H)).eq_or_lt with h | h
  · rw [← h]; exact s0
  · nlinarith

theorem calculus {T : Theory} (W : Wightman T) : Nonempty T.U.Calculus :=
  GoT.Proof.JointSpectrum
    (GoT.Proof.BorelCalculus (GoT.Proof.VectorMeasure GoT.Proof.SymbolBound))
    GoT.Proof.CalculusLaws T.H T.U W.spectrum

end Zero

open Zero

/-- If the two-point functions of the family have average zero, almost no theory of the family is
good. Only the limit clauses, the Wightman clauses and `NoNumber` are used. -/
theorem not_zero {tr : Trajectory} {R : Renormalization tr} {v : Vacua} (h : IsLatticeLimit R v)
    (g : ∀ᵐ l ∂v.μ, Good (v.T l))
    (z : ∀ (V : Fin 2 → Label) f, TimeOrdered f → ∫ l, v.corr l V f ∂v.μ = 0) : False := by
  haveI := v.prob
  obtain ⟨σ, hσ⟩ := h.star
  obtain ⟨box, hbox⟩ := h.converges
  obtain ⟨S, cS, sS⟩ := label_span
  -- each test of the countable family gives zero in almost all theories
  have one (B : Label) (m n : ℕ) :
      ∀ᵐ l ∂v.μ, num (v.W l 2 ![σ B, B]) (bump m n) = 0 := by
    have cb := shr_supp (bump_spec m) n
    have od := ordered cb (bump_pos m n)
    have p : ∀ᵐ l ∂v.μ, 0 ≤ (v.corr l ![σ B, B] ![rf (bump m n), bump m n]).re ∧
        (v.corr l ![σ B, B] ![rf (bump m n), bump m n]).im = 0 := by
      filter_upwards [g, hσ, h.continues] with l gl sl cl
      obtain ⟨K⟩ := calculus gl.wightman
      exact num_pos gl.wightman K (cl 2 ![σ B, B]) (sl B).symm cb (bump_pos m n)
        (shr_real (bump_spec m) n)
    have i := (hbox 2 ![σ B, B] _ od).2.1
    have r : ∫ l, (v.corr l ![σ B, B] ![rf (bump m n), bump m n]).re ∂v.μ = 0 := by
      have := integral_re (𝕜 := ℂ) i
      rw [z _ _ od] at this
      simpa using this
    have := (integral_eq_zero_iff_of_nonneg_ae (p.mono fun l hl => hl.1) i.re).mp r
    filter_upwards [this, p] with l a b
    exact Complex.ext a b.2
  have all : ∀ᵐ l ∂v.μ, ∀ B ∈ S, ∀ m n, num (v.W l 2 ![σ B, B]) (bump m n) = 0 :=
    (ae_ball_iff cS).mpr fun B _ => ae_all_iff.mpr fun m => ae_all_iff.mpr fun n => one B m n
  obtain ⟨l, zl, gl, sl, cl, ol, -, V, -, hV⟩ :=
    (all.and (g.and (hσ.and (h.continues.and (h.onto.and
      ((null_strict h).mono fun l hl => And.intro trivial hl)))))).exists
  obtain ⟨K⟩ := calculus gl.wightman
  -- in one theory all fields annihilate the vacuum
  have kill (B : Label) (f : Test) (cf : HasCompactSupport f) :
      (v.T l).field (v.read l B) f (v.T l).Ω = 0 := by
    have hB : B ∈ Submodule.span ℂ S := sS ▸ Submodule.mem_top
    induction hB using Submodule.span_induction with
    | mem B hB =>
      have := st_zero gl.wightman K (cl 2 ![σ B, B]) (sl B).symm (zl B hB) cf
      exact Subtype.ext this
    | zero => simp
    | add B C _ _ hB hC => simp [hB, hC]
    | smul c B _ hB => simp [hB]
  obtain ⟨u, u0, hu⟩ := exists_excited gl.wightman gl.no_number ⟨_, hV⟩
  refine u0 (vacuum_kills gl.wightman (fun B f cf => ?_) u hu)
  obtain ⟨B, rfl⟩ := ol B
  exact kill B f cf

/-- The lattice two-point functions of a limit with good theories do not all tend to zero. -/
theorem not_limit_zero {tr : Trajectory} {R : Renormalization tr} {v : Vacua}
    (h : IsLatticeLimit R v) (g : ∀ᵐ l ∂v.μ, Good (v.T l)) :
    ¬ ∀ (V : Fin 2 → Label) (f : Fin 2 → Test), TimeOrdered f →
      ∀ᶠ i in atTop, Tendsto (fun N => R.corr i N V f) atTop (𝓝 0) := by
  intro c
  refine not_zero h g fun V f hf => ?_
  obtain ⟨box, hbox⟩ := h.converges
  obtain ⟨a, -, b⟩ := hbox 2 V f hf
  refine tendsto_nhds_unique b (tendsto_const_nhds.congr' ?_)
  filter_upwards [a, c V f hf] with i x y using tendsto_nhds_unique y x

theorem corr_ren_zero {tr : Trajectory} {R : Renormalization tr} (r : R.ren = 0) (i N : ℕ)
    (V : Fin 2 → Label) (f : Fin 2 → Test) : R.corr i N V f = 0 := by
  have s (B : Label) (f : Test) : R.smear i N B f = 0 := by
    funext U
    simp [Renormalization.smear, r]
  have e : expect (n := tr.size i N) (tr.β i N) (tr.m i N) (fun _ => 0) = 0 := by
    simp [expect]
  have F (B : Label) (f : Test) (U) : R.field i N B f U = 0 := by
    simp only [Renormalization.field, s, Pi.zero_apply, zero_sub, neg_eq_zero]
    exact (congrArg _ e).trans (map_zero _)
  simp only [Renormalization.corr, F, List.ofFn_succ, List.prod_cons, zero_mul]
  exact e

/-- Lattice fields that are identically zero have no limit with good theories. -/
theorem not_ren_zero {tr : Trajectory} {R : Renormalization tr} {v : Vacua} (h : IsLatticeLimit R v)
    (g : ∀ᵐ l ∂v.μ, Good (v.T l)) : R.ren ≠ 0 := fun r =>
  not_limit_zero h g fun V f _ => Eventually.of_forall fun i => by
    simpa only [corr_ren_zero r] using tendsto_const_nhds

end LatticeGap
