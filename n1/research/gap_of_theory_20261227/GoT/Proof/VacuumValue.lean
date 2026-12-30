import GoT.Compat
import GoT.Lib.Labels
import GoT.Lib.Shrink
import GoT.Lib.Lorentz
import GoT.Stmt.VacuumValue

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace GoT.FourierTransform
open Complex Matrix Filter Topology MeasureTheory

namespace GoT
namespace VacuumValue

/-! ## A functional that kills derivatives is a multiple of the integral

Copied from `GoT/Proof/StaticField.lean`, which a proof may not import. -/

section hadamard
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `∫₀¹ tᵏ f(t x) dt` -/
def ray (k : ℕ) (f : E4 → F) (x : E4) : F := ∫ t in (0 : ℝ)..1, t ^ k • f (t • x)

/-- smooth with bounded derivatives -/
def Bdd (f : E4 → F) : Prop := ContDiff ℝ ∞ f ∧ ∀ n, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C

theorem Bdd.fderiv {f : E4 → F} (h : Bdd f) : Bdd (fderiv ℝ f) :=
  ⟨h.1.fderiv_right (m := ∞) (by simp), fun n => by
    obtain ⟨C, hC⟩ := h.2 (n + 1)
    exact ⟨C, fun x => by rw [norm_iteratedFDeriv_fderiv]; exact hC x⟩⟩

theorem ray_cont (k : ℕ) {f : E4 → F} (c : Continuous f) (x : E4) :
    Continuous fun t : ℝ => t ^ k • f (t • x) := by fun_prop

theorem ray_deriv [CompleteSpace F] (k : ℕ) {f : E4 → F} (h : Bdd f) (x : E4) :
    HasFDerivAt (ray k f) (ray (k + 1) (_root_.fderiv ℝ f) x) x := by
  obtain ⟨C, hC⟩ := h.2 1
  have d := h.1.differentiable (by simp)
  have hC' (y) : ‖_root_.fderiv ℝ f y‖ ≤ C := by
    have := hC y
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
  have cd : Continuous (_root_.fderiv ℝ f) := h.fderiv.1.continuous
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x t => t ^ k • f (t • x))
    (F' := fun x t => t ^ (k + 1) • _root_.fderiv ℝ f (t • x)) (bound := fun _ => C) (ε := 1) one_pos
    (Eventually.of_forall fun y => (ray_cont k d.continuous y).aestronglyMeasurable)
    ((ray_cont k d.continuous x).intervalIntegrable _ _)
    (ray_cont (k + 1) cd x).aestronglyMeasurable' ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun t ht y _ => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [norm_pow, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans (hC' _)
  · refine Eventually.of_forall fun t _ y _ => ?_
    have a : HasFDerivAt (fun y : E4 => t • y) (t • ContinuousLinearMap.id ℝ E4) y :=
      (hasFDerivAt_id y).const_smul t
    have b := ((d (t • y)).hasFDerivAt.comp y a).const_smul (t ^ k)
    have e : t ^ (k + 1) • _root_.fderiv ℝ f (t • y) =
        t ^ k • (_root_.fderiv ℝ f (t • y)).comp (t • ContinuousLinearMap.id ℝ E4) := by
      refine ContinuousLinearMap.ext fun z => ?_
      simp [pow_succ, smul_smul]
    beta_reduce
    rw [e]
    exact b

theorem ray_bdd (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℕ) {f : E4 → F}, Bdd f →
    ContDiff ℝ n (ray k f) ∧ ∃ C, ∀ x, ‖iteratedFDeriv ℝ n (ray k f) x‖ ≤ C := by
  induction n with
  | zero =>
    intro F _ _ _ k f h
    refine ⟨contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (ray_deriv k h x).continuousAt), ?_⟩
    obtain ⟨C, hC⟩ := h.2 0
    refine ⟨C, fun x => ?_⟩
    simp only [norm_iteratedFDeriv_zero] at hC ⊢
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun t ht => ?_).trans (by simp)
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [norm_smul, norm_pow, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans (hC _)
  | succ n ih =>
    intro F _ _ _ k f h
    have e : _root_.fderiv ℝ (ray k f) = ray (k + 1) (_root_.fderiv ℝ f) :=
      funext fun x => (ray_deriv k h x).fderiv
    obtain ⟨a, C, hC⟩ := ih (k + 1) h.fderiv
    refine ⟨?_, C, fun x => ?_⟩
    · rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      exact ⟨fun x => (ray_deriv k h x).differentiableAt, by simp, by rwa [e]⟩
    · rw [← norm_iteratedFDeriv_fderiv, e]
      exact hC x

theorem ray_temperate [CompleteSpace F] {f : E4 → F} (h : Bdd f) :
    (ray 0 f).HasTemperateGrowth := by
  refine ⟨contDiff_infty.mpr fun n => (ray_bdd n 0 h).1, fun n => ?_⟩
  obtain ⟨C, hC⟩ := (ray_bdd n 0 h).2
  exact ⟨0, C, fun x => by simpa using hC x⟩

end hadamard

theorem test_bdd (f : Test) : Bdd (f : E4 → ℂ) := ⟨f.smooth _, fun n => by
  obtain ⟨C, hC⟩ := f.decay 0 n
  exact ⟨C, fun x => by simpa using hC.2 x⟩⟩

/-- Hadamard's formula. -/
theorem hadamard (f : Test) (x : E4) :
    f x - f 0 = ∑ μ, (x μ : ℂ) * ray 0 (dt μ f) x := by
  have e (t : ℝ) : HasDerivAt (fun t : ℝ => f (t • x)) (∑ μ, (x μ : ℂ) * dt μ f (t • x)) t := by
    have a : HasDerivAt (fun t : ℝ => t • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    have b := (f.differentiableAt (x := t • x)).hasFDerivAt.comp_hasDerivAt t a
    have q : fderiv ℝ f (t • x) x = ∑ μ, (x μ : ℂ) * dt μ f (t • x) := by
      have k : x = ∑ μ, x μ • EuclideanSpace.single μ (1 : ℝ) := by
        have := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x
        simpa using this.symm
      calc fderiv ℝ f (t • x) x = fderiv ℝ f (t • x) (∑ μ, x μ • EuclideanSpace.single μ (1 : ℝ)) :=
            congrArg _ k
        _ = _ := by simp only [map_sum, map_smul, dt_apply, Complex.real_smul]
    rw [← q]
    exact b
  have c (μ) : Continuous fun t : ℝ => dt μ f (t • x) := by
    have := (dt μ f).continuous
    fun_prop
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => e t)
    ((continuous_finset_sum _ fun μ _ => continuous_const.mul (c μ)).intervalIntegrable _ _)
  simp only [one_smul, zero_smul] at this
  rw [← this, intervalIntegral.integral_finset_sum
    (f := fun μ (t : ℝ) => (x μ : ℂ) * dt μ f (t • x))
    fun μ _ => (continuous_const.mul (c μ)).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [intervalIntegral.integral_const_mul]
  simp [ray]

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- A linear map on tests that kills all derivatives, after the Fourier transform. -/
theorem kill (L : Test →ₗ[ℂ] M) (hL : ∀ μ f, L (dt μ f) = 0) (f g : Test) :
    L (𝓕⁻ (f 0 • g)) = L (𝓕⁻ (g 0 • f)) := by
  have cg (μ : Fin 4) : (fun x : E4 => ((⟪x, EuclideanSpace.single μ (1 : ℝ)⟫_ℝ : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have z (μ) (k : Test) : L (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ
      (fun x : E4 => ⟪x, EuclideanSpace.single μ (1 : ℝ)⟫_ℝ) k)) = 0 := by
    have := hL μ (𝓕⁻ k)
    rw [dt, SchwartzMap.lineDerivOp_fourierInv_eq, FourierTransform.fourierInv_smul, map_smul] at this
    exact (smul_eq_zero.mp this).resolve_left (by simp [Real.pi_ne_zero])
  have one (f g : Test) : ∃ G : Fin 4 → Test, ∀ x, f x * g x - f 0 * g x = ∑ μ, (x μ : ℂ) * G μ x := by
    refine ⟨fun μ => SchwartzMap.smulLeftCLM ℂ (ray 0 (dt μ f)) g, fun x => ?_⟩
    simp only [SchwartzMap.smulLeftCLM_apply_apply (ray_temperate (test_bdd _)), smul_eq_mul]
    rw [← sub_mul, hadamard, Finset.sum_mul]
    exact Finset.sum_congr rfl fun μ _ => by ring
  obtain ⟨G, hG⟩ := one f g
  obtain ⟨K, hK⟩ := one g f
  have e : f 0 • g = g 0 • f + ∑ μ, (SchwartzMap.smulLeftCLM ℂ
      (fun x : E4 => ⟪x, EuclideanSpace.single μ (1 : ℝ)⟫_ℝ) (K μ - G μ)) := by
    ext x
    have a := hG x
    have b := hK x
    have s : ∀ μ, SchwartzMap.smulLeftCLM ℂ (fun x : E4 => ⟪x, EuclideanSpace.single μ (1 : ℝ)⟫_ℝ)
        (K μ - G μ) x = (x μ : ℂ) * K μ x - (x μ : ℂ) * G μ x := fun μ => by
      rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
      simp [EuclideanSpace.inner_single_right, mul_sub]
    simp only [GoT.add_apply, GoT.smul_apply, GoT.sum_apply, s, smul_eq_mul,
      Finset.sum_sub_distrib, ← a, ← b]
    ring
  have fi (s : Finset (Fin 4)) (q : Fin 4 → Test) : 𝓕⁻ (∑ μ ∈ s, q μ) = ∑ μ ∈ s, 𝓕⁻ (q μ) := by
    exact map_sum (FourierTransform.fourierInvCLM ℂ Test) q s
  rw [e, FourierTransform.fourierInv_add, map_add, fi, map_sum, Finset.sum_eq_zero fun μ _ => z μ _,
    add_zero]

theorem eq_integral (L : Test →ₗ[ℂ] M) (hL : ∀ μ f, L (dt μ f) = 0) (h0 : Test) (one : ∫ x, h0 x = 1)
    (h : Test) : L h = (∫ x, h x) • L h0 := by
  have k := kill L hL (𝓕 h0) (𝓕 h)
  have i (f : Test) : (𝓕 f) 0 = ∫ x, f x := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']; simp
  rw [i, i, one, FourierTransform.fourierInv_smul, FourierTransform.fourierInv_smul, map_smul,
    map_smul, one_smul] at k
  simpa using k

/-! ## A bounded translation invariant functional kills derivatives -/

theorem line_comm (a b : E4) (f : Test) :
    LineDeriv.lineDerivOp a (LineDeriv.lineDerivOp b f) =
      LineDeriv.lineDerivOp b (LineDeriv.lineDerivOp a f) := by
  ext x
  have k (a b : E4) : (LineDeriv.lineDerivOp a (LineDeriv.lineDerivOp b f) : Test) x =
      fderiv ℝ (fderiv ℝ f) x a b := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have : ((LineDeriv.lineDerivOp b f : Test) : E4 → ℂ) = fun y => fderiv ℝ f y b := rfl
    rw [this]
    have d : DifferentiableAt ℝ (fderiv ℝ f) x :=
      ((f.smooth 2).fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x
    rw [fderiv_clm_apply d (differentiableAt_const _)]
    simp
  rw [k, k]
  exact ((f.smooth 2).contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

theorem iter_comm {n : ℕ} (m : Fin n → E4) (e : E4) (f : Test) :
    LineDeriv.iteratedLineDerivOp m (LineDeriv.lineDerivOp e f) =
      LineDeriv.lineDerivOp e (LineDeriv.iteratedLineDerivOp m f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left, ih, line_comm]

theorem line_shift (a e : E4) (f : Test) : LineDeriv.lineDerivOp e (f.compSubConstCLM ℂ a) =
    (LineDeriv.lineDerivOp e f : Test).compSubConstCLM ℂ a := by
  ext x
  rw [SchwartzMap.compSubConstCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact congrArg (fun L : E4 →L[ℝ] ℂ => L e) (fderiv_comp_sub a)

theorem iter_shift {n : ℕ} (m : Fin n → E4) (a : E4) (f : Test) :
    LineDeriv.iteratedLineDerivOp m (f.compSubConstCLM ℂ a) =
      (LineDeriv.iteratedLineDerivOp m f : Test).compSubConstCLM ℂ a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left, ih, line_shift]

/-- Error of the difference quotient, `h(x - t e) - h(x) + t ∂_e h(x)`. -/
def err (e : E4) (h : Test) (t : ℝ) : Test :=
  h.compSubConstCLM ℂ (t • e) - h + (t : ℂ) • LineDeriv.lineDerivOp e h

theorem iter_err {n : ℕ} (m : Fin n → E4) (e : E4) (h : Test) (t : ℝ) :
    LineDeriv.iteratedLineDerivOp m (err e h t) = err e (LineDeriv.iteratedLineDerivOp m h) t := by
  have s (c : ℂ) (f : Test) : (LineDeriv.iteratedLineDerivOp m (c • f) : Test) =
      c • LineDeriv.iteratedLineDerivOp m f := LineDeriv.iteratedLineDerivOp_smul m c f
  rw [err, LineDeriv.iteratedLineDerivOp_add, sub_eq_add_neg, LineDeriv.iteratedLineDerivOp_add,
    ← neg_one_smul ℂ h, s, s, iter_comm, iter_shift, err, neg_one_smul, sub_eq_add_neg]

/-- Taylor's formula of second order along a line. -/
theorem taylor (e : E4) (f : Test) (x : E4) (B : ℝ)
    (hB : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖(LineDeriv.lineDerivOp e (LineDeriv.lineDerivOp e f) : Test) (x - s • e)‖ ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖err e f t x‖ ≤ B * t ^ 2 := by
  have l (g : Test) (s : ℝ) : HasDerivAt (fun s : ℝ => g (x - s • e))
      (-(LineDeriv.lineDerivOp e g : Test) (x - s • e)) s := by
    have a : HasDerivAt (fun s : ℝ => x - s • e) (-e) s := by
      simpa using ((hasDerivAt_id s).smul_const e).const_sub x
    have b := g.differentiableAt (x := x - s • e) |>.hasFDerivAt.comp_hasDerivAt s a
    rw [map_neg] at b
    exact b
  have one : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖(LineDeriv.lineDerivOp e f : Test) (x - s • e) -
      (LineDeriv.lineDerivOp e f : Test) x‖ ≤ B * s := by
    intro s hs
    have := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
      (fun s _ => (l (LineDeriv.lineDerivOp e f) s).hasDerivWithinAt)
      (fun s hs => by rw [norm_neg]; exact hB s ⟨hs.1, hs.2.le⟩) s hs
    simpa using this
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  have two := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t) (C := B * t)
    (f := fun s : ℝ => f (x - s • e) + (s : ℂ) * (LineDeriv.lineDerivOp e f : Test) x)
    (fun s _ => ((l f s).add ((hasDerivAt_id s).ofReal_comp.mul_const _)).hasDerivWithinAt)
    (fun s hs => by
      have := one s ⟨hs.1, hs.2.le.trans ht.2⟩
      rw [← norm_neg] at this
      refine le_trans (le_of_eq ?_) (this.trans (mul_le_mul_of_nonneg_left hs.2.le B0))
      congr 1
      simp; ring) t ⟨ht.1, le_rfl⟩
  refine le_trans (le_of_eq ?_) (two.trans (le_of_eq (by ring)))
  congr 1
  simp [err]; ring

theorem line_two {n : ℕ} (e : E4) (m : Fin n → E4) (h : Test) (x : E4) :
    (LineDeriv.lineDerivOp e (LineDeriv.lineDerivOp e
        (LineDeriv.iteratedLineDerivOp m h)) : Test) x =
      iteratedFDeriv ℝ (n + 2) h x (Fin.cons e (Fin.cons e m)) := by
  have a : (LineDeriv.iteratedLineDerivOp (Fin.cons e (Fin.cons e m) : Fin (n + 2) → E4) h : Test) =
      LineDeriv.lineDerivOp e (LineDeriv.lineDerivOp e (LineDeriv.iteratedLineDerivOp m h)) := by
    rw [LineDeriv.iteratedLineDerivOp_succ_left, Fin.cons_zero, Fin.tail_cons,
      LineDeriv.iteratedLineDerivOp_succ_left, Fin.cons_zero, Fin.tail_cons]
  rw [← a, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]

theorem line_two_norm {n : ℕ} (e : E4) (e1 : ‖e‖ = 1) (m : Fin n → E4) (h : Test) (x : E4) :
    ‖(LineDeriv.lineDerivOp e (LineDeriv.lineDerivOp e
        (LineDeriv.iteratedLineDerivOp m h)) : Test) x‖ ≤
      ‖iteratedFDeriv ℝ (n + 2) h x‖ * ∏ i, ‖m i‖ := by
  rw [line_two]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans (le_of_eq ?_)
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp [e1]

theorem err_seminorm (e : E4) (e1 : ‖e‖ = 1) (h : Test) (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, SchwartzMap.seminorm ℂ k n (err e h t) ≤ C * t ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S, ∀ x, (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ (n + 2) h x‖ ≤ S := ⟨_, fun x =>
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, n + 2)) le_rfl le_rfl h x⟩
  have S0 : 0 ≤ S := le_trans (by positivity) (hS 0)
  refine ⟨2 ^ k * S, by positivity, fun t ht => ?_⟩
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun x => ?_
  have p : 0 < (1 + ‖x‖) ^ k := by positivity
  have key : ‖iteratedFDeriv ℝ n (err e h t) x‖ ≤ 2 ^ k * S / (1 + ‖x‖) ^ k * t ^ 2 := by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
    rw [← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv, iter_err]
    refine (taylor e _ x (2 ^ k * S / (1 + ‖x‖) ^ k * ∏ i, ‖m i‖) (fun s hs => ?_) ht).trans
      (le_of_eq (by ring))
    refine (line_two_norm e e1 m h _).trans ?_
    have P0 : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
    generalize ∏ i, ‖m i‖ = P at P0 ⊢
    have key : ‖iteratedFDeriv ℝ (n + 2) h (x - s • e)‖ ≤ 2 ^ k * S / (1 + ‖x‖) ^ k := ?_
    · exact mul_le_mul_of_nonneg_right key P0
    rw [le_div_iff₀ p]
    have a : 1 + ‖x‖ ≤ 2 * (1 + ‖x - s • e‖) := by
      have u : ‖x‖ ≤ ‖x - s • e‖ + ‖s • e‖ := by simpa using norm_add_le (x - s • e) (s • e)
      rw [norm_smul, e1, mul_one, Real.norm_of_nonneg hs.1] at u
      linarith [norm_nonneg (x - s • e), hs.2]
    have b := pow_le_pow_left₀ (by positivity) a k
    rw [mul_pow] at b
    calc _ ≤ ‖iteratedFDeriv ℝ (n + 2) h (x - s • e)‖ * (2 ^ k * (1 + ‖x - s • e‖) ^ k) :=
          mul_le_mul_of_nonneg_left b (norm_nonneg _)
      _ = 2 ^ k * ((1 + ‖x - s • e‖) ^ k * ‖iteratedFDeriv ℝ (n + 2) h (x - s • e)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hS _) (by positivity)
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (err e h t) x‖
      ≤ (1 + ‖x‖) ^ k * (2 ^ k * S / (1 + ‖x‖) ^ k * t ^ 2) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (by linarith) k) key (norm_nonneg _) p.le
    _ = _ := by field_simp <;> ring

/-- A translation invariant functional with a Schwartz bound kills derivatives. -/
theorem invariant_dt (L : Test →ₗ[ℂ] ℂ) (C : ℝ) (s : Finset (ℕ × ℕ))
    (b : ∀ h, ‖L h‖ ≤ C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h)
    (inv : ∀ (y : E4) h, L (h.compSubConstCLM ℂ y) = L h) (μ) (h : Test) : L (dt μ h) = 0 := by
  set e : E4 := EuclideanSpace.single μ (1 : ℝ) with he
  have e1 : ‖e‖ = 1 := by simp [he]
  choose D D0 hD using fun i : ℕ × ℕ => err_seminorm e e1 h i.1 i.2
  have bd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖L (dt μ h)‖ ≤ (|C| * ∑ i ∈ s, D i) * t := by
    intro t ht
    have v : L (err e h t) = t * L (dt μ h) := by
      rw [err, map_add, map_sub, inv, sub_self, zero_add, map_smul]; rfl
    have p : s.sup (schwartzSeminormFamily ℂ E4 ℂ) (err e h t) ≤ (∑ i ∈ s, D i) * t ^ 2 := by
      refine Seminorm.finset_sup_apply_le (by have := Finset.sum_nonneg fun i (_ : i ∈ s) => D0 i; positivity)
        fun i hi => ?_
      refine (hD i t ⟨ht.1.le, ht.2⟩).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg t))
      exact Finset.single_le_sum (f := D) (fun i _ => D0 i) hi
    have q := (b (err e h t)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (apply_nonneg _ _))
    have q := q.trans (mul_le_mul_of_nonneg_left p (abs_nonneg C))
    rw [v, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le] at q
    refine le_of_mul_le_mul_left (q.trans (le_of_eq (by ring))) ht.1
  have lim : Tendsto (fun t : ℝ => (|C| * ∑ i ∈ s, D i) * t) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => (|C| * ∑ i ∈ s, D i) * t) (𝓝 0) (𝓝 ((|C| * ∑ i ∈ s, D i) * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine norm_le_zero_iff.mp (ge_of_tendsto lim ?_)
  filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht using bd t ht

/-! ## The vacuum value -/

variable {T : Theory}

/-- `h ↦ ⟨Ω, φ_V(h) Ω⟩`. -/
def om (T : Theory) (V : T.L) : Test →ₗ[ℂ] ℂ where
  toFun h := ⟪(T.Ω : T.H), (T.field V h T.Ω : T.H)⟫_ℂ
  map_add' a b := by simp
  map_smul' c a := by simp

theorem om_bound (h : Core T) (V) : ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ f,
    ‖om T V f‖ ≤ C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) f := by
  obtain ⟨N, hN⟩ := h.field_bound V
  obtain ⟨C, s, hC⟩ := hN 0
  refine ⟨C * ‖(T.U.energy (0 + N) T.Ω : T.H)‖, s, fun f => ?_⟩
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
  rw [h.vacuum_norm, one_mul]
  have := hC f T.Ω
  rw [PoincareRep.energy, pow_zero, Module.End.one_apply] at this
  exact this.trans (le_of_eq (by ring))

theorem om_shift (h : Core T) (V) (y : E4) (f : Test) : om T V (f.compSubConstCLM ℂ y) = om T V f := by
  have e := h.field_trans V y f (f.compSubConstCLM ℂ y) (fun x => by simp) T.Ω
  have v : (⟨T.U.trans y (T.Ω : T.H), PoincareRep.trans_mem T.Ω.2 y⟩ : T.U.smooth) = T.Ω :=
    Subtype.ext (h.vacuum_trans y)
  rw [v] at e
  change ⟪(T.Ω : T.H), (T.field V _ T.Ω : T.H)⟫_ℂ = ⟪(T.Ω : T.H), (T.field V f T.Ω : T.H)⟫_ℂ
  rw [← e]
  conv_lhs => rw [← h.vacuum_trans y]
  exact (T.U.trans y).inner_map_map _ _

theorem om_dt (h : Core T) (V) (μ) (f : Test) : om T V (dt μ f) = 0 := by
  obtain ⟨C, s, b⟩ := om_bound h V
  exact invariant_dt _ C s b (om_shift h V) μ f

theorem om_lor (h : Core T) (A A' : SL2) (hA : A'.1 = A.1.map conj) (V) (f : Test) :
    om T (T.rot (A, A') V) (pb A f) = om T V f := by
  have e := congrArg (fun X : Module.End ℂ T.U.smooth => X T.Ω) (lor_field h A A' hA V f)
  have o : lo T A T.Ω = T.Ω := Subtype.ext (h.vacuum_lor A)
  simp only [Module.End.mul_apply, o] at e
  change ⟪(T.Ω : T.H), (T.field _ _ T.Ω : T.H)⟫_ℂ = ⟪(T.Ω : T.H), (T.field V f T.Ω : T.H)⟫_ℂ
  rw [← e]
  conv_lhs => rw [← h.vacuum_lor A]
  exact (T.U.lor A).inner_map_map _ _

theorem om_var (h : Core T) (α V) (f : Test) : om T (T.δ α V) f = 0 ∧ om T (T.δb α V) f = 0 := by
  constructor
  · change ⟪(T.Ω : T.H), (T.field _ _ T.Ω : T.H)⟫_ℂ = 0
    rw [← (h.variation α V f).1]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, (h.charge_vacuum α).1, map_zero, sub_zero]
    rw [adj_Q h α]; simp [(h.charge_vacuum α).2]
  · change ⟪(T.Ω : T.H), (T.field _ _ T.Ω : T.H)⟫_ℂ = 0
    rw [← (h.variation α V f).2]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, (h.charge_vacuum α).2, map_zero, sub_zero]
    rw [adj_Qb h α]; simp [(h.charge_vacuum α).1]

end VacuumValue

open VacuumValue in
theorem Proof.VacuumValue (D : Stmt.RealFormDense) : Stmt.VacuumValue := fun T h => by
  obtain ⟨e, he⟩ := exists_shrinks 0
  set k := e 0
  have one : ∫ x, k x = 1 := (he 0).2.1
  let vev : T.L →ₗ[ℂ] ℂ :=
    { toFun := fun V => om T V k
      map_add' := fun a b => by simp [om]
      map_smul' := fun c a => by simp [om] }
  have val (V) (f : Test) : om T V f = vev V * ∫ x, f x := by
    rw [eq_integral (om T V) (om_dt h V) k one f, smul_eq_mul, mul_comm]; rfl
  have lor (A A' : SL2) (hA : A'.1 = A.1.map conj) (V) : vev (T.rot (A, A') V) = vev V := by
    -- the Jacobian is one because the condensate is a scalar with a nonzero value
    have a (V) : vev (T.rot (A, A') V) * ∫ x, pb A k x = vev V := by
      rw [← val, om_lor h A A' hA]; rfl
    obtain ⟨v, v0, hv⟩ := h.condensate
    have p : vev T.φ = v := by
      have : vev T.φ = v * ∫ x, k x := hv k
      rw [this, one, mul_one]
    have j := a T.φ
    rw [(h.φ_scalar _).1, p] at j
    have j1 : ∫ x, pb A k x = 1 := mul_left_cancel₀ v0 (j.trans (mul_one v).symm)
    have := a V
    rwa [j1, mul_one] at this
  refine ⟨vev, val, fun μ V => ?_, fun α V => ⟨(om_var h α V k).1, (om_var h α V k).2⟩,
    fun g V => ?_, fun V => ?_⟩
  · change ⟪(T.Ω : T.H), (T.field _ _ T.Ω : T.H)⟫_ℂ = 0
    rw [field_dt h, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right]
    exact mul_eq_zero_of_right _ (om_dt h V μ k)
  · obtain ⟨A, B⟩ := g
    obtain ⟨p, hp⟩ := isPoly_rot h V vev
    have := D (p - .C (vev V)) (fun A A' hA => by
      rw [map_sub, ← hp, MvPolynomial.eval_C]; exact sub_eq_zero.mpr (lor A A' hA V)) A B
    rwa [map_sub, ← hp, MvPolynomial.eval_C, sub_eq_zero] at this
  · have a : om T V (cj k) = conj (om T (T.star V) k) := by
      have := adj_field h V (cj k) T.Ω T.Ω
      rw [cj_cj] at this
      exact this.trans (inner_conj_symm _ _).symm
    have i : ∫ x, cj k x = 1 := by
      simp only [cj_apply]; rw [integral_conj, one, map_one]
    rw [val, i, mul_one] at a
    rw [a]
    exact (Complex.conj_conj _).symm

end GoT
