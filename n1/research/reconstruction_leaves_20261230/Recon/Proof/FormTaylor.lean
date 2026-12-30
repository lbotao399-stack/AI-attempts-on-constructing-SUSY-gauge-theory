import Recon.Proof.FieldLimit
import Recon.Proof.HeatSymm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The node `FormTaylor`

With `δ = ε/2`, `a = heat δ u`, `b = heat δ v`, the function `t ↦ ⟪a, P (t + δ) b⟫` is smooth up to `t = 0`, where it is `⟪u, P ε v⟫`.
Taylor at `t = 1`, evaluated at `t = 0`. The remainder is the bounded operator `∫₀¹ t^N / N! P t dt`. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag

namespace Recon

/-! ## Functions only -/

theorem taylor_deriv (F : ℕ → ℝ → ℂ) (t : ℝ) (h : ∀ j, HasDerivAt (F j) (-F (j + 1) t) t) (n : ℕ) :
    HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.range (n + 1), ((t ^ j / j.factorial : ℝ) : ℂ) * F j t)
      (-(((t ^ n / n.factorial : ℝ) : ℂ) * F (n + 1) t)) t := by
  induction n with
  | zero => simpa using h 0
  | succ n ih =>
    have p : HasDerivAt (fun t : ℝ => ((t ^ (n + 1) / (n + 1).factorial : ℝ) : ℂ)) ((t ^ n / n.factorial : ℝ) : ℂ) t := by
      have := ((hasDerivAt_pow (n + 1) t).div_const ((n + 1).factorial : ℝ)).ofReal_comp
      convert this using 2
      rw [Nat.factorial_succ]; push_cast
      have : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    simp_rw [Finset.sum_range_succ _ (n + 1)]
    convert ih.add (p.mul (h (n + 1))) using 1
    ring

theorem taylor (F : ℕ → ℝ → ℂ) (h : ∀ j, ∀ t, 0 ≤ t → HasDerivAt (F j) (-F (j + 1) t) t) (n : ℕ) :
    F 0 0 = ∑ j ∈ Finset.range (n + 1), ((1 / j.factorial : ℝ) : ℂ) * F j 1 + ∫ t in (0 : ℝ)..1, ((t ^ n / n.factorial : ℝ) : ℂ) * F (n + 1) t := by
  have u : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t ht => taylor_deriv F t (fun j => h j t (u ▸ ht).1) n) (by
    refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
    have c := (h (n + 1) t (u ▸ ht).1).continuousAt
    have : Continuous fun t : ℝ => ((t ^ n / n.factorial : ℝ) : ℂ) := by fun_prop
    exact (this.continuousAt.mul c).neg)
  rw [intervalIntegral.integral_neg] at k
  have z : ∑ j ∈ Finset.range (n + 1), (((0 : ℝ) ^ j / j.factorial : ℝ) : ℂ) * F j 0 = F 0 0 := by
    rw [Finset.sum_range_succ']; simp
  rw [z] at k
  simp only [one_pow] at k
  linear_combination k

/-! ## The form at positive times -/

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H) {κ : ℝ → Test} (L : HeatLaws U κ)
  {P : ℝ → H →L[ℂ] H} (p : PointForm U κ P)

include L p in
theorem form_heat {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) (u v : H) : ⟪heat U κ δ u, P t (heat U κ δ v)⟫_ℂ = ⟪u, P (t + δ) v⟫_ℂ := by
  rw [L.symm δ hδ, p.heat t δ ht hδ]

include L in
theorem heat_deriv {t : ℝ} (ht : 0 < t) (v : U.smooth) : HasDerivAt (fun t => heat U κ t (v : H)) (-heat U κ t (U.P 0 v : H)) t := by
  have := L.deriv t ht (v : H)
  rwa [show U.P 0 ⟨heat U κ t (v : H), L.mem t v⟩ = Energy.act U (κ t) (U.P 0 v) from Energy.P_act U 0 (κ t) v] at this

include L p in
theorem form_deriv {t : ℝ} (ht : 0 < t) (u v : U.smooth) :
    HasDerivAt (fun t => ⟪(u : H), P t (v : H)⟫_ℂ) (-(⟪(u : H), P t (U.P 0 v : H)⟫_ℂ + ⟪(U.P 0 u : H), P t (v : H)⟫_ℂ)) t := by
  have h2 : 0 < t / 2 := by linarith
  have s : HasDerivAt (fun x : ℝ => x - t / 2) 1 t := (hasDerivAt_id t).sub_const _
  have e : t - t / 2 = t / 2 := by ring
  have du := (e ▸ heat_deriv U L h2 u : HasDerivAt (fun t => heat U κ t (u : H)) _ (t - t / 2)).scomp t s
  have dv := (e ▸ heat_deriv U L h2 v : HasDerivAt (fun t => heat U κ t (v : H)) _ (t - t / 2)).scomp t s
  have dP := (((P (t / 2)).restrictScalars ℝ).hasFDerivAt (x := heat U κ (t - t / 2) (v : H))).comp_hasDerivAt t dv
  have d := du.inner ℂ dP
  refine (d.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds (show t / 2 < t by linarith)] with x hx
    have := form_heat U L p h2 (sub_pos.mpr hx) (u : H) (v : H)
    rw [add_sub_cancel] at this
    exact this.symm
  · have q (a b : H) : ⟪heat U κ (t / 2) a, P (t / 2) (heat U κ (t / 2) b)⟫_ℂ = ⟪a, P t b⟫_ℂ := by
      rw [form_heat U L p h2 h2, add_halves]
    simp only [Function.comp_apply, one_smul, ContinuousLinearMap.coe_restrictScalars', map_neg, inner_neg_left, inner_neg_right, e, q]
    ring

include L p in
/-- `t ↦ P t v` is norm continuous for positive `t`. -/
theorem form_continuousOn (v : H) : ContinuousOn (fun t => P t v) (Set.Ioi 0) := by
  intro t ht
  have h2 : 0 < t / 2 := half_pos ht
  refine ContinuousAt.continuousWithinAt ?_
  have s : Tendsto (fun x : ℝ => x - t / 2) (𝓝 t) (𝓝 (t / 2)) := by
    have : Continuous fun x : ℝ => x - t / 2 := by fun_prop
    simpa only [sub_half] using this.tendsto t
  have c (w : H) : Tendsto (fun x => heat U κ (x - t / 2) w) (𝓝 t) (𝓝 (heat U κ (t / 2) w)) := (L.deriv _ h2 w).continuousAt.tendsto.comp s
  have a := ((P (t / 2)).continuous.tendsto _).comp (c v)
  have near : ∀ᶠ x in 𝓝 t, t / 2 < x := lt_mem_nhds (half_lt_self ht)
  have g : Tendsto (fun x => heat U κ (x - t / 2) (P (t / 2) (heat U κ (x - t / 2) v))) (𝓝 t)
      (𝓝 (heat U κ (t / 2) (P (t / 2) (heat U κ (t / 2) v)))) := by
    have z := (tendsto_iff_norm_sub_tendsto_zero.mp a)
    have z' : Tendsto (fun x => heat U κ (x - t / 2) (P (t / 2) (heat U κ (x - t / 2) v) - P (t / 2) (heat U κ (t / 2) v))) (𝓝 t) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ z
      filter_upwards [near] with x hx using L.norm _ (sub_pos.mpr hx) _
    simpa using z'.add (c (P (t / 2) (heat U κ (t / 2) v)))
  rw [p.heat _ _ h2 h2, add_halves] at g
  refine g.congr' ?_
  filter_upwards [near] with x hx
  rw [p.heat _ _ h2 (sub_pos.mpr hx), add_sub_cancel]

include L p in
/-- The remainder `∫₀¹ t^N / N! P t dt` is a bounded operator. -/
theorem exists_remainder : ∃ (N : ℕ) (B : H →L[ℂ] H), ∀ u v, ⟪u, B v⟫_ℂ = ∫ t in (0 : ℝ)..1, ((t ^ N / N.factorial : ℝ) : ℂ) * ⟪u, P t v⟫_ℂ := by
  obtain ⟨N, C, hC⟩ := p.bound
  let f (v : H) (t : ℝ) : H := ((t ^ N / N.factorial : ℝ) : ℂ) • P t v
  have b (v : H) (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) : ‖f v t‖ ≤ C / N.factorial * ‖v‖ := by
    have t0 := ht.1
    have F : (0 : ℝ) < N.factorial := by positivity
    have := ((P t).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hC t ht.1 ht.2) (norm_nonneg v))
    rw [norm_smul, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have i (v : H) : IntervalIntegrable (f v) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.mono' (g := fun _ => C / N.factorial * ‖v‖) (integrable_const _) ?_
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall (b v)))
    have c : Continuous fun t : ℝ => ((t ^ N / N.factorial : ℝ) : ℂ) := by fun_prop
    exact (c.continuousOn.smul ((form_continuousOn U L p v).mono fun t ht => ht.1)).aestronglyMeasurable measurableSet_Ioc
  let T : H →ₗ[ℂ] H :=
    { toFun := fun v => ∫ t in (0 : ℝ)..1, f v t
      map_add' := fun v w => by rw [← intervalIntegral.integral_add (i v) (i w)]; simp [f]
      map_smul' := fun c v => by rw [RingHom.id_apply, ← intervalIntegral.integral_smul]; simp only [f, map_smul, smul_comm c] }
  refine ⟨N, T.mkContinuous (C / N.factorial) fun v => ?_, fun u v => ?_⟩
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (f := f v) (C := C / N.factorial * ‖v‖)
      (fun t ht => b v t (by rwa [Set.uIoc_of_le zero_le_one] at ht))
    simpa using this
  · have := (innerSL ℂ u).intervalIntegral_comp_comm (i v)
    simp only [f, innerSL_apply, inner_smul_right] at this
    exact this.symm
end

/-- **The node `FormTaylor`.** -/
theorem formTaylor (h : HeatCalculus) : FormTaylor := by
  intro H _ _ _ U sp κ hκ P p
  have L := h H U sp κ hκ
  obtain ⟨N, R, hR⟩ := exists_remainder U L p
  refine ⟨N + 1, fun j => if j = N + 1 then R else ((1 / j.factorial : ℝ) : ℂ) • P 1, fun ε hε u v u' v' hu hv => ?_⟩
  have hδ : 0 < ε / 2 := half_pos hε
  let a : U.smooth := ⟨heat U κ (ε / 2) u, L.mem _ u⟩
  let b : U.smooth := ⟨heat U κ (ε / 2) v, L.mem _ v⟩
  have hh (w : H) : heat U κ ε w = heat U κ (ε / 2) (heat U κ (ε / 2) w) := by rw [L.add _ hδ _ hδ, add_halves]
  have ha : u' = Energy.act U (κ (ε / 2)) a := Subtype.ext (hu.trans (hh u))
  have hb : v' = Energy.act U (κ (ε / 2)) b := Subtype.ext (hv.trans (hh v))
  have pw (n : ℕ) (w : U.smooth) : (U.P 0 ^ n) (Energy.act U (κ (ε / 2)) w) = Energy.act U (κ (ε / 2)) ((U.P 0 ^ n) w) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, Energy.P_act]
  let G (i k : ℕ) (t : ℝ) : ℂ := ⟪((U.P 0 ^ i) a : H), P (t + ε / 2) ((U.P 0 ^ k) b : H)⟫_ℂ
  let F (j : ℕ) (t : ℝ) : ℂ := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) * G i (j - i) t
  have hG (i k : ℕ) (t : ℝ) (ht : 0 < t) : ⟪((U.P 0 ^ i) u' : H), P t ((U.P 0 ^ k) v' : H)⟫_ℂ = G i k t := by
    rw [ha, hb, pw, pw]
    exact form_heat U L p ht hδ _ _
  have dG (i k : ℕ) (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (G i k) (-(G i (k + 1) t + G (i + 1) k t)) t := by
    have := (form_deriv U L p (add_pos_of_nonneg_of_pos ht hδ) ((U.P 0 ^ i) a) ((U.P 0 ^ k) b)).comp_add_const t (ε / 2)
    simpa only [G, pow_succ', Module.End.mul_apply] using this
  have dF (j : ℕ) (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (F j) (-F (j + 1) t) t := by
    have := HasDerivAt.sum (u := Finset.range (j + 1)) fun i _ => (dG i (j - i) t ht).const_mul (j.choose i : ℂ)
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [F])).congr_deriv ?_
    have e := Finset.sum_choose_succ_mul (fun i k => G i k t) j
    simp only [F]
    rw [e, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [show j + 1 - i = j - i + 1 by have := Finset.mem_range.mp hi; omega]
    ring
  have k := taylor F dF N
  have z : F 0 0 = ⟪u, P ε v⟫_ℂ := by
    have := form_heat U L p hδ hδ u v
    rw [add_halves] at this
    simpa [F, G] using this
  rw [z] at k
  rw [k, Finset.sum_range_succ _ (N + 1)]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [if_neg (Finset.mem_range.mp hj).ne]
    rw [ContinuousLinearMap.smul_apply, inner_smul_right, hG _ _ _ one_pos]
    ring
  · simp only [if_true, hR]
    have ig (i m : ℕ) : IntervalIntegrable (fun t : ℝ => ((t ^ N / N.factorial : ℝ) : ℂ) * G i m t) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      have : Continuous fun t : ℝ => ((t ^ N / N.factorial : ℝ) : ℂ) := by fun_prop
      exact this.continuousAt.mul (dG i m t ht.1).continuousAt
    simp only [F, Finset.mul_sum]
    rw [intervalIntegral.integral_finset_sum fun i _ => by simpa only [mul_left_comm] using (ig i (N + 1 - i)).const_mul ((N + 1).choose i : ℂ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [Set.uIoc_of_le zero_le_one] at ht
    simp only [hG _ _ _ ht.1]
    ring

example (h : HeatCalculus) : FormTaylor := formTaylor h

end Recon
