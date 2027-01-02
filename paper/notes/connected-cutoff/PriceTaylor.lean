import YM.Extra.WILSON_STARTUP.Residual

noncomputable section
set_option autoImplicit false

namespace Paper.Occupied
open YM YM.WilsonStartup Function
open scoped ContDiff

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Restrict the joint derivative to variations of the second input. -/
private theorem price_slice_le (L : H → E → F) (hL : ContDiff ℝ ∞ (uncurry L))
    (a : H) (x : E) (q : ℕ) :
    ‖iteratedFDeriv ℝ q (L a) x‖ ≤ ‖iteratedFDeriv ℝ q (uncurry L) (a, x)‖ := by
  let I := (LinearIsometry.inr ℝ H E).toContinuousLinearMap
  let D : H × E → F := fun z => uncurry L ((a, 0) + z)
  have hD : ContDiff ℝ ∞ D :=
    hL.comp (f := fun z : H × E => (a, 0) + z) (contDiff_const.add contDiff_id)
  have hI (y : E) : (a, 0) + I y = (a, y) := by
    change (a + 0, (0 : E) + y) = (a, y)
    simp
  have he : L a = D ∘ I := by
    funext y
    change L a y = uncurry L ((a, 0) + I y)
    exact congrArg (uncurry L) (hI y).symm
  rw [he, I.iteratedFDeriv_comp_right hD x (i := q) (ENat.natCast_le_of_coe_top_le_withTop le_rfl q)]
  unfold D
  rw [iteratedFDeriv_comp_add_left (f := uncurry L) q (a, 0) (I x), hI]
  exact (iteratedFDeriv ℝ q (uncurry L) (a, x)).norm_compContinuous_linearIsometry_le
    (E := fun _ : Fin q => E) (fun _ => LinearIsometry.inr ℝ H E)

/-- Repeated mean-value estimates consume one vanishing derivative at each step. -/
private theorem price_from_jets {q : ℕ} {f : E → F} (hf : ContDiff ℝ ∞ f)
    (h : FlatAt q f 0) {C r : ℝ} (hp : 0 ≤ C)
    (hb : ∀ y, ‖y‖ ≤ r → ‖iteratedFDeriv ℝ q f y‖ ≤ C) (x : E) (hx : ‖x‖ ≤ r) :
    ‖f x‖ ≤ C * ‖x‖ ^ q := by
  have estimate (d : ℕ) : ∀ j : ℕ, j + d = q → ∀ y : E, ‖y‖ ≤ r →
      ‖iteratedFDeriv ℝ j f y‖ ≤ C * ‖y‖ ^ d := by
    induction d with
    | zero =>
      intro j hj y hy
      rw [show j = q by omega, pow_zero, mul_one]
      exact hb y hy
    | succ d ih =>
      intro j hj y hy
      have hder : ∀ z ∈ Metric.closedBall (0 : E) ‖y‖,
          ‖fderiv ℝ (iteratedFDeriv ℝ j f) z‖ ≤ C * ‖y‖ ^ d := by
        intro z hz
        have hzy : ‖z‖ ≤ ‖y‖ := by simpa using hz
        rw [norm_fderiv_iteratedFDeriv]
        exact (ih (j + 1) (by omega) z (hzy.trans hy)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzy d) hp)
      have hv := (convex_closedBall (0 : E) ‖y‖).norm_image_sub_le_of_norm_fderiv_le
        (f := iteratedFDeriv ℝ j f) (𝕜 := ℝ)
        (fun z _ => hf.differentiable_iteratedFDeriv (m := j)
          (ENat.natCast_lt_of_coe_top_le_withTop le_rfl j) z)
        hder (x := 0) (y := y) (by simp) (by simp)
      rw [h j (by omega), sub_zero, sub_zero, mul_assoc, ← pow_succ] at hv
      exact hv
  simpa only [norm_iteratedFDeriv_zero] using estimate q 0 (Nat.zero_add _) x hx

/-- The same constant works for all allowed parameters in the compact set. -/
theorem smooth_flat_price [FiniteDimensional ℝ E] (K : Set H) (hK : IsCompact K) (r : ℝ)
    (L : H → E → F) (hL : ContDiff ℝ ∞ (uncurry L)) (P : H → Prop) (q : ℕ)
    (h : ∀ a ∈ K, P a → FlatAt q (L a) 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ K, P a → ∀ x, ‖x‖ ≤ r → ‖L a x‖ ≤ C * ‖x‖ ^ q := by
  letI := FiniteDimensional.proper ℝ E
  have hq : Continuous (iteratedFDeriv ℝ q (uncurry L)) :=
    hL.continuous_iteratedFDeriv (m := q) (ENat.natCast_le_of_coe_top_le_withTop le_rfl q)
  obtain ⟨M, hM⟩ := (hK.prod (isCompact_closedBall (0 : E) r)).exists_bound_of_continuousOn
    hq.continuousOn
  have hp : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨max 1 M, hp, ?_⟩
  intro a ha hP
  have hs : ContDiff ℝ ∞ (L a) :=
    hL.comp (f := fun x : E => (a, x)) (contDiff_const.prodMk contDiff_id)
  refine price_from_jets hs (h a ha hP) hp.le (r := r) ?_
  intro y hy
  have hmem : y ∈ Metric.closedBall (0 : E) r := by simpa using hy
  exact (price_slice_le L hL a y q).trans ((hM (a, y) ⟨ha, hmem⟩).trans (le_max_right _ _))

/-- A derivative in the real variable followed by restriction to zero loses one order. -/
theorem smooth_partial_zero {q : ℕ} {f : E × ℝ → F} (h : FlatAt q f 0)
    (hf : ContDiff ℝ ∞ f) :
    FlatAt (q - 1) (fun x : E => deriv (fun t => f (x, t)) 0) 0 := by
  let J := ContinuousLinearMap.inl ℝ E ℝ
  let B := ContinuousLinearMap.apply ℝ F ((0, 1) : E × ℝ)
  obtain ⟨hdiff, hder⟩ := contDiff_infty_iff_fderiv.mp hf
  have hd : ContDiff ℝ (q - 1 : ℕ) (fderiv ℝ f) :=
    hder.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl (q - 1))
  have d : FlatAt (q - 1) (fderiv ℝ f) (J 0) := by
    intro i hi
    apply norm_eq_zero.mp
    rw [map_zero, norm_iteratedFDeriv_fderiv, h (i + 1) (by omega), norm_zero]
  have restricted := d.comp (u := J) (a := 0) hd.contDiffAt J.contDiff.contDiffAt
  have hid : (fun x : E => deriv (fun t => f (x, t)) 0) = B ∘ (fderiv ℝ f ∘ J) := by
    funext x
    have line : HasDerivAt (fun t : ℝ => (x, t)) ((0, 1) : E × ℝ) 0 :=
      (hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id' (0 : ℝ))
    exact ((hdiff (x, 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) line).deriv
  rw [hid]
  intro i hi
  rw [B.iteratedFDeriv_comp_left (hd.comp J.contDiff).contDiffAt (i := i) (Nat.cast_le.mpr hi.le),
    restricted i hi]
  ext1 v
  exact map_zero B

end Paper.Occupied
end
