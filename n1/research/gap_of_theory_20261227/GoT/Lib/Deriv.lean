import GoT.Compat
import GoT.Lib.Move
import GoT.Lib.Labels

/-!
# Derivatives of translated test functions and of the orbit of a vector

`hasDerivAt_tr`: a map of tests bounded by Schwartz seminorms can be differentiated along translations.
`gen_field`: the commutator of a generator with a field. From the proof of `FieldTranslation`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace GoT.LineDeriv
open Complex Matrix Filter Topology

namespace GoT

namespace Deriv

/-! ## Difference quotients of a test function converge in the Schwartz topology -/

/-- translation of a test function by `a` -/
abbrev tr (a : E4) : Test →L[ℂ] Test := SchwartzMap.compSubConstCLM ℂ a

theorem tr_zero (f : Test) : tr 0 f = f := by ext x; simp

theorem ld_tr (a e : E4) (f : Test) : ∂_{e} (tr a f) = tr a (∂_{e} f) := by
  ext x
  change fderiv ℝ (fun x => f (x - a)) x e = fderiv ℝ f (x - a) e
  rw [fderiv_comp_sub]

theorem ld_comm (a e : E4) (f : Test) : ∂_{a} (∂_{e} f) = ∂_{e} (∂_{a} f) := by
  ext x
  have d : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((f.smooth 2).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have k (a b : E4) : ∂_{a} (∂_{b} f) x = fderiv ℝ (fderiv ℝ f) x a b := by
    change fderiv ℝ (fun y => fderiv ℝ f y b) x a = _
    rw [fderiv_clm_apply d (differentiableAt_const b)]
    simp
  rw [k, k]
  exact ((f.smooth 2).contDiffAt.isSymmSndFDerivAt (by simp)).eq a e

theorem ild_tr {n : ℕ} (m : Fin n → E4) (a : E4) (f : Test) : ∂^{m} (tr a f) = tr a (∂^{m} f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [LineDeriv.iteratedLineDerivOp_succ_left, ih, ld_tr,
      LineDeriv.iteratedLineDerivOp_succ_left]

theorem ild_ld {n : ℕ} (m : Fin n → E4) (e : E4) (f : Test) :
    ∂^{m} (∂_{e} f) = ∂_{e} (∂^{m} f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [LineDeriv.iteratedLineDerivOp_succ_left, ih, ld_comm,
      LineDeriv.iteratedLineDerivOp_succ_left]

theorem ild_sub {n : ℕ} (m : Fin n → E4) (f g : Test) : ∂^{m} (f - g) = ∂^{m} f - ∂^{m} g :=
  map_sub (LineDeriv.iteratedLineDerivOpCLM ℂ ℂ m) f g

/-- Seminorms from bounds on iterated line derivatives. -/
theorem semi_le (k n : ℕ) (f : Test) {M : ℝ} (M0 : 0 ≤ M)
    (h : ∀ x (m : Fin n → E4), ‖x‖ ^ k * ‖∂^{m} f x‖ ≤ M * ∏ i, ‖m i‖) :
    SchwartzMap.seminorm ℂ k n f ≤ M := by
  refine SchwartzMap.seminorm_le_bound ℂ k n f M0 fun x => ?_
  have h' (m : Fin n → E4) : ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x m‖ ≤ M * ∏ i, ‖m i‖ := by
    rw [← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]; exact h x m
  have e : ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ = ‖(‖x‖ ^ k) • iteratedFDeriv ℝ n f x‖ := by
    rw [norm_smul, norm_pow, norm_norm]
  rw [e]
  refine ContinuousMultilinearMap.opNorm_le_bound M0 fun m => ?_
  rw [ContinuousMultilinearMap.smul_apply, norm_smul, norm_pow, norm_norm]
  exact h' m

theorem le_semi (k n : ℕ) (f : Test) (x : E4) (m : Fin n → E4) :
    ‖x‖ ^ k * ‖∂^{m} f x‖ ≤ SchwartzMap.seminorm ℂ k n f * ∏ i, ‖m i‖ := by
  rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  calc _ ≤ ‖x‖ ^ k * (‖iteratedFDeriv ℝ n f x‖ * ∏ i, ‖m i‖) := by
        gcongr; exact ContinuousMultilinearMap.le_opNorm _ _
    _ = (‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) * ∏ i, ‖m i‖ := by ring
    _ ≤ _ := by gcongr; exact SchwartzMap.le_seminorm ℂ k n f x

/-- Mean value inequality for a path of test functions. -/
theorem mean (k n : ℕ) (u u' : ℝ → Test) (s M : ℝ) (M0 : 0 ≤ M)
    (d : ∀ (m : Fin n → E4) x r, HasDerivAt (fun r => ∂^{m} (u r) x) (∂^{m} (u' r) x) r)
    (b : ∀ r, |r| ≤ |s| → SchwartzMap.seminorm ℂ k n (u' r) ≤ M) :
    SchwartzMap.seminorm ℂ k n (u s - u 0) ≤ M * |s| := by
  refine semi_le k n _ (by positivity) fun x m => ?_
  have c : Convex ℝ (Metric.closedBall (0 : ℝ) |s|) := convex_closedBall _ _
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun r => ((‖x‖ ^ k : ℝ) : ℂ) * ∂^{m} (u r) x) (f' := fun r => ((‖x‖ ^ k : ℝ) : ℂ) * ∂^{m} (u' r) x)
    (s := Metric.closedBall (0 : ℝ) |s|) (x := 0) (y := s) (C := M * ∏ i, ‖m i‖)
    (fun r _ => ((d m x r).const_mul _).hasDerivWithinAt)
    (fun r hr => by
      rw [norm_mul, norm_real, norm_pow, norm_norm]
      refine (le_semi k n _ x m).trans ?_
      gcongr
      exact b r (by simpa using hr)) c (by simp) (by simp)
  rw [ild_sub]
  change ‖x‖ ^ k * ‖∂^{m} (u s) x - ∂^{m} (u 0) x‖ ≤ _
  rw [← mul_sub, norm_mul, norm_real, norm_pow, norm_norm, sub_zero, Real.norm_eq_abs] at this
  linarith

theorem semi_tr (k n : ℕ) (g : Test) (R : ℝ) (R0 : 0 ≤ R) :
    ∃ M, 0 ≤ M ∧ ∀ y, ‖y‖ ≤ R → SchwartzMap.seminorm ℂ k n (tr y g) ≤ M := by
  refine ⟨2 ^ (k - 1) * (SchwartzMap.seminorm ℂ k n g + R ^ k * SchwartzMap.seminorm ℂ 0 n g),
    by positivity, fun y hy => ?_⟩
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun x => ?_
  have e : iteratedFDeriv ℝ n (tr y g) x = iteratedFDeriv ℝ n g (x - y) :=
    congrFun (iteratedFDeriv_comp_sub' (𝕜 := ℝ) (f := g) n y) x
  rw [e]
  have a : ‖x‖ ^ k ≤ 2 ^ (k - 1) * (‖x - y‖ ^ k + R ^ k) := by
    refine le_trans ?_ (add_pow_le (norm_nonneg _) R0 k)
    gcongr
    have := norm_add_le (x - y) y
    rw [sub_add_cancel] at this
    linarith
  have b := SchwartzMap.le_seminorm ℂ k n g (x - y)
  have c := SchwartzMap.le_seminorm ℂ 0 n g (x - y)
  rw [pow_zero, one_mul] at c
  calc _ ≤ 2 ^ (k - 1) * (‖x - y‖ ^ k + R ^ k) * ‖iteratedFDeriv ℝ n g (x - y)‖ := by gcongr
    _ = 2 ^ (k - 1) * (‖x - y‖ ^ k * ‖iteratedFDeriv ℝ n g (x - y)‖ +
        R ^ k * ‖iteratedFDeriv ℝ n g (x - y)‖) := by ring
    _ ≤ _ := by gcongr

theorem deriv_tr {n : ℕ} (f : Test) (e : E4) (m : Fin n → E4) (x : E4) (r : ℝ) :
    HasDerivAt (fun r : ℝ => ∂^{m} (tr (r • e) f) x) (-(∂^{m} (tr (r • e) (∂_{e} f)) x)) r := by
  simp only [ild_tr, ild_ld]
  generalize (∂^{m} f : Test) = g
  change HasDerivAt (fun r : ℝ => g (x - r • e)) (-(fderiv ℝ g (x - r • e) e)) r
  have a : HasDerivAt (fun r : ℝ => x - r • e) (-e) r := by
    simpa using ((hasDerivAt_id r).smul_const e).const_sub x
  exact ((SchwartzMap.hasFDerivAt g (x - r • e)).comp_hasDerivAt r a).congr_deriv (map_neg _ _)

/-- First order: `f(· - s e) - f = O(s)`. -/
theorem first (k n : ℕ) (f : Test) (e : E4) : ∃ C, 0 ≤ C ∧ ∀ s : ℝ, |s| ≤ 1 →
    SchwartzMap.seminorm ℂ k n (tr (s • e) f - f) ≤ C * |s| := by
  obtain ⟨M, M0, hM⟩ := semi_tr k n (∂_{e} f) ‖e‖ (norm_nonneg e)
  refine ⟨M, M0, fun s hs => ?_⟩
  have := mean k n (fun r => tr (r • e) f) (fun r => -tr (r • e) (∂_{e} f)) s M M0
    (fun m x r => by
      rw [LineDeriv.iteratedLineDerivOp_neg]
      exact deriv_tr f e m x r)
    (fun r hr => by
      rw [map_neg_eq_map]
      refine hM _ ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg e) (hr.trans hs))
  simpa [tr_zero] using this

/-- Second order: `f(· - s e) - f + s ∂_e f = O(s²)`. -/
theorem second (k n : ℕ) (f : Test) (e : E4) : ∃ C, 0 ≤ C ∧ ∀ s : ℝ, |s| ≤ 1 →
    SchwartzMap.seminorm ℂ k n (tr (s • e) f - f + (s : ℂ) • ∂_{e} f) ≤ C * |s| ^ 2 := by
  obtain ⟨M, M0, hM⟩ := first k n (∂_{e} f) e
  refine ⟨M, M0, fun s hs => ?_⟩
  have := mean k n (fun r => tr (r • e) f - (-(r : ℂ)) • ∂_{e} f)
    (fun r => ∂_{e} f - tr (r • e) (∂_{e} f)) s (M * |s|) (by positivity)
    (fun m x r => by
      simp only [ild_sub, LineDeriv.iteratedLineDerivOp_smul]
      have a := deriv_tr f e m x r
      have b : HasDerivAt (fun r : ℝ => (-(r : ℂ)) * ∂^{m} (∂_{e} f) x) (-1 * ∂^{m} (∂_{e} f) x) r :=
        ((hasDerivAt_id r).ofReal_comp.neg).mul_const _
      refine (a.sub b).congr_deriv ?_
      change _ = ∂^{m} (∂_{e} f) x - ∂^{m} (tr (r • e) (∂_{e} f)) x
      ring)
    (fun r hr => by
      rw [map_sub_rev]
      exact (hM r (hr.trans hs)).trans (by gcongr))
  convert this using 1
  · congr 1
    simp only [neg_smul, sub_neg_eq_add, ofReal_zero, zero_smul, neg_zero, sub_zero, tr_zero]
    abel
  · ring

theorem second_sup (S : Finset (ℕ × ℕ)) (f : Test) (e : E4) : ∃ C, 0 ≤ C ∧ ∀ s : ℝ, |s| ≤ 1 →
    S.sup (schwartzSeminormFamily ℂ E4 ℂ) (tr (s • e) f - f + (s : ℂ) • ∂_{e} f) ≤ C * |s| ^ 2 := by
  choose C C0 hC using fun i : ℕ × ℕ => second i.1 i.2 f e
  refine ⟨∑ i ∈ S, C i, Finset.sum_nonneg fun i _ => C0 i, fun s hs => ?_⟩
  refine Seminorm.finset_sup_apply_le (by have := Finset.sum_nonneg fun i (_ : i ∈ S) => C0 i; positivity)
    fun i hi => (hC i s hs).trans ?_
  gcongr
  exact Finset.single_le_sum (fun i _ => C0 i) hi

/-- A continuous linear map on test functions may be differentiated along translations. -/
theorem hasDerivAt_tr {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] (L : Test →ₗ[ℂ] H)
    (S : Finset (ℕ × ℕ)) (C : ℝ) (b : ∀ f, ‖L f‖ ≤ C * S.sup (schwartzSeminormFamily ℂ E4 ℂ) f)
    (f : Test) (e : E4) :
    HasDerivAt (fun r : ℝ => L (tr (r • e) f)) (-L (∂_{e} f)) 0 := by
  obtain ⟨D, D0, hD⟩ := second_sup S f e
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have o : (fun h : ℝ => h ^ 2) =o[𝓝 0] fun h : ℝ => h := by
    simpa using Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (m := 1) (n := 2) (by norm_num)
  refine Asymptotics.IsBigO.trans_isLittleO ?_ o
  refine Asymptotics.IsBigO.of_bound (|C| * D) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with s hs
  have hs : |s| ≤ 1 := by simpa using hs
  have eq : L (tr ((0 + s) • e) f) - L (tr ((0 : ℝ) • e) f) - s • -L (∂_{e} f) =
      L (tr (s • e) f - f + (s : ℂ) • ∂_{e} f) := by
    rw [map_add, map_sub, map_smul, zero_add, zero_smul, tr_zero, smul_neg, sub_neg_eq_add, Complex.coe_smul]
  rw [eq, norm_pow, Real.norm_eq_abs]
  calc _ ≤ C * _ := b _
    _ ≤ |C| * _ := by gcongr; exact le_abs_self C
    _ ≤ |C| * (D * |s| ^ 2) := by gcongr; exact hD s hs
    _ = _ := by ring

/-! ## The commutator -/

/-- complex conjugate of a test function -/
def cj (f : Test) : Test := SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) f

theorem cj_apply (f : Test) (x) : cj f x = conj (f x) := rfl

theorem ld_cj (e : E4) (f : Test) : ∂_{e} (cj f) = cj (∂_{e} f) := by
  ext x
  change fderiv ℝ (fun x => (Complex.conjCLE : ℂ →L[ℝ] ℂ) (f x)) x e = conj (fderiv ℝ f x e)
  have k : HasFDerivAt (fun x => (Complex.conjCLE : ℂ →L[ℝ] ℂ) (f x)) _ x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x (f.hasFDerivAt x)
  rw [k.fderiv]
  rfl

variable {T : Theory}

open Theory

theorem orbit_deriv (v : T.U.smooth) (e : E4) :
    HasDerivAt (fun r : ℝ => T.U.trans (r • e) (v : T.H)) (T.U.gen e v : T.H) 0 := by
  have sm : ContDiff ℝ ∞ fun x => T.U.trans x (v : T.H) := v.2
  have d : HasFDerivAt (fun x => T.U.trans x (v : T.H))
      (fderiv ℝ (fun x => T.U.trans x (v : T.H)) 0) ((0 : ℝ) • e) := by
    rw [zero_smul]
    exact ((sm.differentiable (by simp)) 0).hasFDerivAt
  have a : HasDerivAt (fun r : ℝ => r • e) e 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
  exact d.comp_hasDerivAt (0 : ℝ) a

/-- `[gen_e, φ_V(h)] = -φ_V(∂_e h)`. -/
theorem gen_field (h : Core T) (e : E4) (V : T.L) (f : Test) :
    T.U.gen e * T.field V f - T.field V f * T.U.gen e = -T.field V (∂_{e} f) := by
  refine LinearMap.ext fun v => Move.ext_weak T.U fun w => ?_
  let L : Test →ₗ[ℂ] T.H :=
    T.U.smooth.subtype ∘ₗ (LinearMap.applyₗ w) ∘ₗ T.field (T.star V)
  have hL (g) : L g = (T.field (T.star V) g w : T.H) := rfl
  obtain ⟨N, hN⟩ := h.field_bound (T.star V)
  obtain ⟨C, S, b⟩ := hN 0
  have dA := hasDerivAt_tr L S (C * ‖(T.U.energy (0 + N) w : T.H)‖) (fun g => by
    have := b g w
    rw [show T.U.energy 0 = 1 from pow_zero _] at this
    rw [hL]
    refine this.trans (le_of_eq (by ring))) (cj f) e
  have dB := orbit_deriv v e
  have d1 := dA.inner ℂ dB
  have d2 := (hasDerivAt_const (0 : ℝ) (w : T.H)).inner ℂ (orbit_deriv (T.field V f v) e)
  have eq : (fun r : ℝ => ⟪L (tr (r • e) (cj f)), T.U.trans (r • e) (v : T.H)⟫_ℂ) =
      fun r : ℝ => ⟪(w : T.H), T.U.trans (r • e) (T.field V f v : T.H)⟫_ℂ := by
    funext r
    have m := congrArg (Subtype.val) (Move.move_field h V f (r • e) v)
    change T.U.trans (r • e) (T.field V f v : T.H) = _ at m
    rw [m, h.field_star V _ (tr (r • e) (cj f)) (fun x => rfl)]
    rfl
  rw [eq] at d1
  have k := d2.unique d1
  have t0 : T.U.trans ((0 : ℝ) • e) (v : T.H) = v := by rw [zero_smul, Move.trans_zero]
  rw [t0, zero_smul, tr_zero, inner_zero_left,
    add_zero, inner_neg_left, hL, hL, ld_cj, ← h.field_star V f (cj f) (cj_apply f),
    ← h.field_star V _ (cj (∂_{e} f)) (cj_apply _)] at k
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, Module.End.mul_apply, Submodule.coe_sub,
    Submodule.coe_neg, inner_sub_right, inner_neg_right]
  rw [k]
  ring

end Deriv

end GoT
