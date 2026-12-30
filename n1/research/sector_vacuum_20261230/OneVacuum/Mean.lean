import GoT.Lib.Band
import GoT.Lib.Smear
import Mathlib.Analysis.InnerProductSpace.MeanErgodic

/-! # The mean ergodic theorem for the translations

One contraction, the smear `S = ∫ g(x) U(x) dx` with a positive test function `g` of integral one, has the same fixed vectors as all
translations (`fixed_of_smear`). So the averages of the powers of `S` converge to the projection on the translation-invariant vectors
(`mean`). Each power of `S` is a smear with a test function that does not depend on the representation (`pow_smear`). -/

noncomputable section

open scoped ContDiff ComplexConjugate InnerProductSpace Topology
open MeasureTheory Filter GoT

namespace OneVacuum

/-- A nonnegative test function with integral one, positive near zero. -/
structure Weight where
  g : Test
  r : E4 → ℝ
  real : ∀ x, g x = (r x : ℂ)
  nonneg : ∀ x, 0 ≤ r x
  near : ∀ x, ‖x‖ < 1 → 0 < r x
  one : ∫ x, r x = 1

theorem exists_weight : Nonempty Weight := by
  let φ : ContDiffBump (0 : E4) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let r : E4 → ℝ := φ.normed volume
  have sm : ContDiff ℝ ∞ fun x => (r x : ℂ) := Complex.ofRealCLM.contDiff.comp φ.contDiff_normed
  have cs : HasCompactSupport fun x => (r x : ℂ) := φ.hasCompactSupport_normed.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)
  refine ⟨cs.toSchwartzMap sm, r, fun x => rfl, φ.nonneg_normed, fun x hx => ?_, φ.integral_normed⟩
  have : x ∈ Function.support r := by
    rw [φ.support_normed_eq]; simpa [φ] using hx
  exact (φ.nonneg_normed x).lt_of_ne' this

variable (w : Weight)

theorem Weight.cont : Continuous w.r := by
  have : w.r = fun x => (w.g x).re := funext fun x => by rw [w.real, Complex.ofReal_re]
  rw [this]; exact Complex.continuous_re.comp w.g.continuous

theorem Weight.integrable : Integrable w.r := by
  have : w.r = fun x => (w.g x).re := funext fun x => by rw [w.real, Complex.ofReal_re]
  rw [this]; exact (w.g.integrable (μ := volume)).re

section rep
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H)

/-- The vectors fixed by all translations. -/
def fixed : Submodule ℂ H where
  carrier := {v | ∀ x, U.trans x v = v}
  add_mem' := fun a b x => by rw [map_add, a x, b x]
  zero_mem' := fun x => map_zero _
  smul_mem' := fun c v h x => by rw [map_smul, h x]

theorem smear_fixed {v : H} (h : ∀ x, U.trans x v = v) : Band.smear U w.g v = v := by
  rw [Band.smear_apply]
  simp only [h, w.real]
  rw [integral_smul_const, integral_complex_ofReal, w.one, Complex.ofReal_one, one_smul]

omit [CompleteSpace H] in
theorem smear_norm (v : H) : ‖Band.smear U w.g v‖ ≤ ‖v‖ := by
  rw [Band.smear_apply]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp only [norm_smul, LinearIsometryEquiv.norm_map, integral_mul_const, w.real, Complex.norm_real, Real.norm_of_nonneg (w.nonneg _), w.one, one_mul]

theorem fixed_near {v : H} (h : Band.smear U w.g v = v) {x : E4} (hx : ‖x‖ < 1) : U.trans x v = v := by
  let u : E4 → ℝ := fun x => w.r x * (‖v‖ ^ 2 - (⟪v, U.trans x v⟫_ℂ).re)
  have low (x) : (⟪v, U.trans x v⟫_ℂ).re ≤ ‖v‖ ^ 2 := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (le_of_eq ?_))
    rw [LinearIsometryEquiv.norm_map, sq]
  have c : Continuous fun x => (⟪v, U.trans x v⟫_ℂ).re := Complex.continuous_re.comp (continuous_const.inner (U.trans_continuous v))
  have ii : Integrable fun x => ⟪v, w.g x • U.trans x v⟫_ℂ := (PoincareRep.smear_integrable U w.g v).const_inner v
  have i2 : Integrable fun x => w.r x * (⟪v, U.trans x v⟫_ℂ).re := by
    refine ii.re.congr (Eventually.of_forall fun x => ?_)
    simp [inner_smul_right, w.real]
  have z : ∫ x, u x = 0 := by
    have e : ∫ x, w.r x * (⟪v, U.trans x v⟫_ℂ).re = ‖v‖ ^ 2 := by
      have a : ∫ x, ⟪v, w.g x • U.trans x v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        rw [integral_inner (PoincareRep.smear_integrable U w.g v), ← Band.smear_apply, h, inner_self_eq_norm_sq_to_K]; norm_cast
      have b := congrArg Complex.re a
      rw [Complex.ofReal_re] at b
      rw [← b]
      refine Eq.trans ?_ (integral_re ii)
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [inner_smul_right, w.real]
    simp only [u, mul_sub]
    rw [integral_sub (w.integrable.mul_const _) i2, integral_mul_const, w.one, e, one_mul, sub_self]
  have iu : Integrable u := by
    simp only [u, mul_sub]
    exact (w.integrable.mul_const _).sub i2
  have uc : Continuous u := w.cont.mul (continuous_const.sub c)
  have un (x) : 0 ≤ u x := mul_nonneg (w.nonneg x) (sub_nonneg.mpr (low x))
  have u0 : u = 0 := (uc.ae_eq_iff_eq volume continuous_zero).mp ((integral_eq_zero_iff_of_nonneg un iu).mp z)
  have e : (⟪v, U.trans x v⟫_ℂ).re = ‖v‖ ^ 2 := by
    have := congrFun u0 x
    simp only [u, Pi.zero_apply, mul_eq_zero, (w.near x hx).ne', false_or] at this
    linarith
  have n : ‖U.trans x v - v‖ ^ 2 = 0 := by
    rw [@norm_sub_sq ℂ, LinearIsometryEquiv.norm_map, ← inner_conj_symm, RCLike.conj_re]
    change ‖v‖ ^ 2 - 2 * (⟪v, U.trans x v⟫_ℂ).re + ‖v‖ ^ 2 = 0
    rw [e]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp n))

theorem fixed_of_smear {v : H} (h : Band.smear U w.g v = v) (x : E4) : U.trans x v = v := by
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  have n0 : (0 : ℝ) < n := (norm_nonneg x).trans_lt hn
  have m (k : ℕ) : U.trans (k • ((n : ℝ)⁻¹ • x)) v = v := by
    induction k with
    | zero => rw [zero_smul]; exact Smear.trans_zero U v
    | succ k ih =>
      rw [succ_nsmul, U.trans_add, fixed_near w U h, ih]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg n0.le, inv_mul_lt_iff₀ n0, mul_one]; exact hn
  have := m n
  rwa [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ n0.ne'] at this

instance : CompleteSpace (fixed U) := by
  have : IsClosed (fixed U : Set H) := by
    have : (fixed U : Set H) = ⋂ x, {v | U.trans x v = v} := by ext; simp [fixed]
    rw [this]
    exact isClosed_iInter fun x => isClosed_eq (U.trans x).continuous continuous_id
  exact this.completeSpace_coe

/-- The projection on the translation-invariant vectors. -/
def proj (v : H) : H := (fixed U).orthogonalProjection v

/-- The test function of `S ^ (k + 1)`. -/
def pow : ℕ → Test
  | 0 => w.g
  | k + 1 => Band.conv w.g (pow k)

theorem pow_smear (k : ℕ) (v : H) : Band.smear U (pow w k) v = (Band.smear U w.g)^[k + 1] v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow, Band.smear_conv, ih, Function.iterate_succ_apply' _ (k + 1)]

theorem smear_pow_norm (k : ℕ) (v : H) : ‖Band.smear U (pow w k) v‖ ≤ ‖v‖ := by
  induction k with
  | zero => exact smear_norm w U v
  | succ k ih => rw [pow, Band.smear_conv]; exact (smear_norm w U _).trans ih

omit [CompleteSpace H] in
theorem proj_congr {K K' : Submodule ℂ H} [K.HasOrthogonalProjection] [K'.HasOrthogonalProjection] (h : K = K') (v : H) :
    (K.orthogonalProjection v : H) = K'.orthogonalProjection v := by
  subst h; rfl

theorem proj_fixed (v : H) (x : E4) : U.trans x (proj U v) = proj U v := ((fixed U).orthogonalProjection v).2 x

theorem proj_self {v : H} (h : ∀ x, U.trans x v = v) : proj U v = v :=
  Submodule.orthogonalProjection_eq_self_iff.mpr h

/-- **The mean ergodic theorem.** -/
theorem mean (v : H) : Tendsto (fun n : ℕ => (n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, Band.smear U (pow w k) v) atTop (𝓝 (proj U v)) := by
  have e : LinearMap.eqLocus (Band.smear U w.g) 1 = fixed U := by
    ext v
    exact ⟨fun h => fixed_of_smear w U h, fun h => smear_fixed w U h⟩
  have t := ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection (𝕜 := ℂ) (Band.smear U w.g)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa using smear_norm w U v) v
  rw [proj_congr e] at t
  have t' := ((Band.smear U w.g).continuous.tendsto _).comp t
  rw [show Band.smear U w.g ((fixed U).orthogonalProjection v : H) = proj U v from smear_fixed w U (proj_fixed U v)] at t'
  refine t'.congr fun n => ?_
  simp only [Function.comp_apply, birkhoffAverage, birkhoffSum, map_smul, map_sum, pow_smear, Function.iterate_succ_apply', id_eq]

/-- `⟨v, P v⟩ = ‖P v‖²`. -/
theorem inner_proj (v : H) : ⟪v, proj U v⟫_ℂ = ((‖proj U v‖ ^ 2 : ℝ) : ℂ) := by
  have : ⟪v - proj U v, proj U v⟫_ℂ = 0 := Submodule.orthogonalProjection_inner_eq_zero v _ ((fixed U).orthogonalProjection v).2
  rw [inner_sub_left, sub_eq_zero] at this
  rw [this, inner_self_eq_norm_sq_to_K]; norm_cast

/-- `⟨u, P v⟩ = ⟨u, v⟩` for invariant `u`. -/
theorem inner_fixed {u : H} (h : ∀ x, U.trans x u = u) (v : H) : ⟪u, proj U v⟫_ℂ = ⟪u, v⟫_ℂ := by
  have : ⟪v - proj U v, u⟫_ℂ = 0 := Submodule.orthogonalProjection_inner_eq_zero v u h
  rw [← inner_conj_symm, inner_sub_right] at this
  have := (starRingEnd ℂ).injective (this.trans (map_zero _).symm)
  exact (sub_eq_zero.mp this).symm

theorem proj_continuous : Continuous (proj U) := continuous_subtype_val.comp (fixed U).orthogonalProjection.continuous

end rep
end OneVacuum
