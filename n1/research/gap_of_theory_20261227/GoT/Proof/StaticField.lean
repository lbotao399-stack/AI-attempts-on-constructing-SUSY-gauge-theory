import GoT.Compat
import GoT.Lib.Labels
import GoT.Lib.Shrink

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace GoT.FourierTransform
open Complex Matrix Filter Topology MeasureTheory

namespace GoT
namespace StaticField

/-! ## A functional that kills derivatives is a multiple of the integral -/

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

/-! ## Static fields -/

variable {T : Theory}

theorem field_dt_zero (h : Core T) {V : T.L} (s : T.Static V) (μ) (f : Test) :
    T.field V (dt μ f) = 0 := by
  have := field_dt h μ V f
  rw [s μ, map_zero, LinearMap.zero_apply] at this
  exact (smul_eq_zero.mp this.symm).resolve_left (by split_ifs <;> simp)

/-- A static field is the integral of the test times one operator. -/
theorem field_eq (h : Core T) {V : T.L} (s : T.Static V) {k : Test} (one : ∫ x, k x = 1) (f : Test) :
    T.field V f = (∫ x, f x) • T.field V k :=
  eq_integral (T.field V) (field_dt_zero h s) k one f

/-- A density with support at spacelike distance from a compact support. -/
theorem exists_far (g : Test) (hg : HasCompactSupport g) :
    ∃ k : Test, ∫ x, k x = 1 ∧ Spacelike k g := by
  obtain ⟨r, hr⟩ := hg.isCompact.isBounded.subset_closedBall 0
  let R : ℝ := |r|
  have R0 : 0 ≤ R := abs_nonneg r
  let p : E4 := EuclideanSpace.single 1 (4 * R + 4)
  obtain ⟨e, he⟩ := exists_shrinks p
  refine ⟨e 0, (he 0).2.1, fun x hx y hy => ?_⟩
  have a := (he 0).2.2 hx
  have b := hr hy
  rw [Metric.mem_closedBall, dist_eq_norm] at a b
  have a' : ‖x - p‖ ≤ 1 := by simpa using a
  have b' : ‖y‖ ≤ R := by rw [sub_zero] at b; exact b.trans (le_abs_self r)
  have c (z : E4) (i) : |z i| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z i
  have p0 : p 0 = 0 := by simp [p]
  have p1 : p 1 = 4 * R + 4 := by simp [p]
  have x0 := (c (x - p) 0).trans a'
  have x1 := (c (x - p) 1).trans a'
  have y0 := (c y 0).trans b'
  have y1 := (c y 1).trans b'
  simp only [PiLp.sub_apply, p0, p1, abs_le] at x0 x1 y0 y1
  have s : (x 1 - y 1) ^ 2 ≤ spaceSq (x - y) := by
    unfold spaceSq
    exact Finset.single_le_sum (f := fun k : Fin 3 => (x - y) k.succ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ 0)
  refine lt_of_lt_of_le ?_ s
  rw [sq_lt_sq, abs_of_pos (show 0 < x 1 - y 1 by linarith [x1.1, y1.2]), abs_lt]
  constructor <;> linarith [x1.1, y1.2, x0.1, x0.2, y0.1, y0.2]

theorem even_comm (h : Core T) {V : T.L} (s : T.Static V) (e : T.par V = V) {k : Test}
    (one : ∫ x, k x = 1) (W : T.L) (g : Test) (hg : HasCompactSupport g) :
    T.field V k * T.field W g = T.field W g * T.field V k := by
  obtain ⟨k', o', sp⟩ := exists_far g hg
  rw [field_eq h s o' k, one, one_smul]
  exact h.local_even V W e k' g sp

theorem spacelike_symm {f g : Test} (h : Spacelike f g) : Spacelike g f := fun x hx y hy => by
  have := h y hy x hx
  unfold spaceSq at this ⊢
  convert this using 1
  · ring
  · exact Finset.sum_congr rfl fun k _ => by simp only [PiLp.sub_apply]; ring

theorem odd_comm (h : Core T) {V : T.L} (s : T.Static V) (e : T.par V = -V) {k : Test}
    (one : ∫ x, k x = 1) (W : T.L) (g : Test) (hg : HasCompactSupport g) :
    T.field V k * T.field W g = T.field (T.par W) g * T.field V k := by
  obtain ⟨k', o', sp⟩ := exists_far g hg
  rw [field_eq h s o' k, one, one_smul]
  have a := h.local_even (W + T.par W) V (by rw [map_add, par_par, add_comm]) g k'
    (spacelike_symm sp)
  have b := h.local_odd V (W - T.par W) e (by rw [map_sub, par_par, neg_sub]) k' g sp
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, add_mul, mul_add, sub_mul,
    mul_sub] at a b
  have : (2 : ℂ) • (T.field V k' * T.field W g) = (2 : ℂ) • (T.field (T.par W) g * T.field V k') := by
    linear_combination (norm := module) b - a
  exact smul_right_injective _ two_ne_zero this

/-- The vacuum is an eigenvector. -/
theorem vac (h : Core T) {V : T.L} (s : T.Static V) {k : Test} (one : ∫ x, k x = 1) :
    ∃ c : ℂ, T.field V k T.Ω = c • T.Ω := by
  have i (y : E4) : T.U.trans y (T.field V k T.Ω : T.H) = (T.field V k T.Ω : T.H) := by
    rw [h.field_trans V y k (k.compSubConstCLM ℂ y) (fun x => by simp)]
    have v : (⟨T.U.trans y (T.Ω : T.H), PoincareRep.trans_mem T.Ω.2 y⟩ : T.U.smooth) = T.Ω :=
      Subtype.ext (h.vacuum_trans y)
    have o : ∫ x, k.compSubConstCLM ℂ y x = 1 := by
      simp only [SchwartzMap.compSubConstCLM_apply]
      rw [integral_sub_right_eq_self (fun x => k x) y, one]
    rw [v, field_eq h s one, o, one_smul]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h.vacuum_unique _ i)
  exact ⟨c, Subtype.ext hc.symm⟩

theorem even_local (h : Core T) {V : T.L} (s : T.Static V) (e : T.par V = V) {k : Test}
    (one : ∫ x, k x = 1) : ∃ c : ℂ, ∀ w ∈ T.localVectors, T.field V k w = c • w := by
  obtain ⟨c, hc⟩ := vac h s one
  refine ⟨c, fun w hw => ?_⟩
  induction hw using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul a x _ hx => rw [map_smul, hx, smul_comm]
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    induction l with
    | nil => simpa using hc
    | cons p l ih =>
      have := congrArg (fun X : Module.End ℂ T.U.smooth => X ((l.map fun p => T.field p.1 p.2).prod T.Ω))
        (even_comm h s e one p.1 p.2 (hl p (by simp)))
      simp only [Module.End.mul_apply] at this
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, this,
        ih fun q hq => hl q (List.mem_cons_of_mem _ hq), map_smul]

theorem odd_local (h : Core T) {V : T.L} (s : T.Static V) (e : T.par V = -V) {k : Test}
    (one : ∫ x, k x = 1) : ∀ w ∈ T.localVectors, T.field V k w = 0 := by
  have z : T.field V k T.Ω = 0 := by
    obtain ⟨c, hc⟩ := vac h s one
    have o : lo T (-1) T.Ω = T.Ω := Subtype.ext (h.vacuum_lor _)
    have := congrArg (fun X : Module.End ℂ T.U.smooth => X T.Ω) (par_field h V k)
    simp only [Module.End.mul_apply, o, e, map_neg, LinearMap.neg_apply, hc, map_smul] at this
    rw [hc]
    have t : (2 : ℂ) • (c • T.Ω) = 0 := by rw [two_smul]; nth_rw 2 [this]; exact add_neg_cancel _
    exact (smul_eq_zero.mp t).resolve_left two_ne_zero
  intro w hw
  induction hw using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, hx, smul_zero]
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    induction l with
    | nil => simpa using z
    | cons p l ih =>
      have := congrArg (fun X : Module.End ℂ T.U.smooth => X ((l.map fun p => T.field p.1 p.2).prod T.Ω))
        (odd_comm h s e one p.1 p.2 (hl p (by simp)))
      simp only [Module.End.mul_apply] at this
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, this,
        ih fun q hq => hl q (List.mem_cons_of_mem _ hq), map_zero]

/-- A smooth vector orthogonal to the local vectors is zero. -/
theorem local_dense (h : Core T) {a b : T.U.smooth}
    (o : ∀ w ∈ T.localVectors, ⟪(w : T.H), (a : T.H)⟫_ℂ = ⟪(w : T.H), (b : T.H)⟫_ℂ) : a = b := by
  rw [← sub_eq_zero]
  set d := a - b with hd
  have z : ∀ w ∈ T.localVectors, ⟪(w : T.H), (d : T.H)⟫_ℂ = 0 := fun w hw => by
    rw [hd, Submodule.coe_sub, inner_sub_right, o w hw, sub_self]
  by_contra n
  have p : 0 < ‖(d : T.H)‖ := norm_pos_iff.mpr fun q => n (Subtype.ext q)
  obtain ⟨w, hw, l⟩ := h.cyclic d 0 _ p
  have l' : ‖(d : T.H) - w‖ < ‖(d : T.H)‖ := by simpa [PoincareRep.energy] using l
  have k : ‖⟪(d : T.H), (d : T.H)⟫_ℂ‖ ≤ ‖(d : T.H) - w‖ * ‖(d : T.H)‖ := by
    have : ⟪(d : T.H), (d : T.H)⟫_ℂ = ⟪(d : T.H) - w, (d : T.H)⟫_ℂ := by
      rw [inner_sub_left, z w hw, sub_zero]
    rw [this]
    exact norm_inner_le_norm _ _
  rw [inner_self_eq_norm_sq_to_K] at k
  simp at k
  nlinarith

theorem static_star (h : Core T) {V : T.L} (s : T.Static V) : T.Static (T.star V) := fun μ => by
  refine eq_of_field h fun f => ?_
  rw [map_zero, LinearMap.zero_apply, field_dt h]
  have a := adj_field h V (dt μ (cj f))
  rw [field_dt_zero h s, cj_dt, cj_cj] at a
  have b : IsAdj (T := T) 0 0 := fun v w => by simp
  rw [a.unique b, smul_zero]

theorem even_scalar (h : Core T) {V : T.L} (s : T.Static V) (e : T.par V = V) {k : Test}
    (one' : ∫ x, cj k x = 1) :
    ∃ c : ℂ, T.field V k = c • (1 : Module.End ℂ T.U.smooth) := by
  obtain ⟨c, hc⟩ := even_local h (static_star h s)
    (by rw [Theory.par, ← star_rot_lor h (-1) (-1) conj_neg_one]; exact congrArg _ e) one'
  refine ⟨conj c, LinearMap.ext fun v => local_dense h fun w hw => ?_⟩
  rw [adj_field h V k v w, hc w hw]
  simp [mul_comm]

theorem odd_zero (h : Core T) {V : T.L} (s : T.Static V) (e : T.par V = -V) {k : Test}
    (one' : ∫ x, cj k x = 1) : T.field V k = 0 := by
  have z := odd_local h (static_star h s) (by
    rw [Theory.par, ← star_rot_lor h (-1) (-1) conj_neg_one, ← map_neg]; exact congrArg _ e) one'
  refine LinearMap.ext fun v => local_dense h fun w hw => ?_
  rw [adj_field h V k v w, z w hw]
  simp

theorem static_field (h : Core T) (V : T.L) (s : T.Static V) :
    ∃ c : ℂ, ∀ f : Test, T.field V f = (c * ∫ x, f x) • (1 : Module.End ℂ T.U.smooth) := by
  obtain ⟨e, he⟩ := exists_shrinks 0
  set k := e 0
  have one : ∫ x, k x = 1 := (he 0).2.1
  have one' : ∫ x, cj k x = 1 := by
    simp only [cj_apply]; rw [integral_conj, one, map_one]
  have sp : T.Static (T.par V) := fun μ => by rw [← par_der h, s μ, map_zero]
  obtain ⟨c, hc⟩ := even_scalar h (V := V + T.par V) (fun μ => by rw [map_add, s μ, sp μ, add_zero])
    (by rw [map_add, par_par, add_comm]) one'
  have o := odd_zero h (V := V - T.par V) (fun μ => by rw [map_sub, s μ, sp μ, sub_zero])
    (by rw [map_sub, par_par, neg_sub]) one'
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at hc o
  refine ⟨c / 2, fun f => ?_⟩
  rw [field_eq h s one f]
  have : T.field V k = (c / 2) • (1 : Module.End ℂ T.U.smooth) := by
    linear_combination (norm := module) (1 / 2 : ℂ) • hc + (1 / 2 : ℂ) • o
  rw [this, smul_smul, mul_comm]

end StaticField

theorem Proof.StaticField (_ : Stmt.LabelAlgebra) (_ : Stmt.FieldTranslation) : Stmt.StaticField :=
  fun _ h V s => StaticField.static_field h V s

end GoT
