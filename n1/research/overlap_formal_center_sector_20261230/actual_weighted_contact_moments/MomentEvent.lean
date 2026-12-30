import MomentBound

/-! Physical mixed contacts. The same links supply every matrix entry. -/
set_option autoImplicit false
set_option maxRecDepth 6500
noncomputable section
open YM YM.Lattice YM.CF YM.CF.Lat
open Actual1655 Actual1655.Physical Actual1655.Transport MeasureTheory Gauge1655 Finset
open scoped Matrix Polynomial
namespace Moment1655

/-- Good and exceptional budgets for the same measure. -/
theorem split_cost {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Ω → ℝ) (hw : Integrable w μ) (pos : ∀ x, 0 ≤ w x)
    (f : Ω → ℝ) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (F : Set Ω) (hF : MeasurableSet F) (G B : ℝ) (hg : 0 ≤ G)
    (good : ∀ x ∉ F, f x ≤ G) (bad : ∀ x ∈ F, f x ≤ B) :
    Integrable (fun x => f x * w x) μ ∧
    (∫ x, f x * w x ∂μ) ≤ G * (∫ x, w x ∂μ) + B * ∫ x, F.indicator w x ∂μ := by
  have h1 := hw.const_mul G
  have h2 := (hw.indicator hF).const_mul B
  have h := h1.add h2
  have b : (fun x => f x * w x) ≤ (fun x => G * w x) + (fun x => B * F.indicator w x) := by
    intro x
    by_cases u : x ∈ F
    · rw [Pi.add_apply,Set.indicator_of_mem u]
      exact (mul_le_mul_of_nonneg_right (bad x u) (pos x)).trans
        (le_add_of_nonneg_left (mul_nonneg hg (pos x)))
    · rw [Pi.add_apply,Set.indicator_of_notMem u, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (good x u) (pos x)
  have i := h.mono' (hf.aestronglyMeasurable.mul hw.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by
      rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn x) (pos x))]
      exact b x)
  refine ⟨i,(integral_mono i h b).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul]


/-- Transfer a squared fieldwise bound to undivided integrals even at zero. -/
theorem geometric {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g h : Ω → ℝ) (fi : Integrable f μ) (gi : Integrable g μ) (hi : Integrable h μ)
    (fn : ∀ x, 0 ≤ f x) (gn : ∀ x, 0 ≤ g x) (hn : ∀ x, 0 ≤ h x)
    (point : ∀ x, f x ^ 2 ≤ g x * h x) :
    (∫ x, f x ∂μ) ≤ Real.sqrt ((∫ x, g x ∂μ) * (∫ x, h x ∂μ)) := by
  let u := ∫ x, f x ∂μ
  let v := ∫ x, g x ∂μ
  have un : 0 ≤ u := integral_nonneg fn
  have vn : 0 ≤ v := integral_nonneg gn
  apply Real.le_sqrt_of_sq_le
  rcases vn.eq_or_lt with van | pos
  · have zero := (integral_eq_zero_iff_of_nonneg gn gi).mp van.symm
    have y : f =ᵐ[μ] 0 := by
      apply zero.mono
      intro x hx
      have z := point x
      rw [hx,Pi.zero_apply,zero_mul] at z
      exact sq_eq_zero_iff.mp (le_antisymm z (sq_nonneg _))
    rw [integral_eq_zero_of_ae y,← show 0 = ∫ x, g x ∂μ from van]
    simp
  · have le (x) : 2*u*v * f x ≤ u^2 * g x + v^2 * h x := by
      have gt := gn x
      have ht := hn x
      have ft := fn x
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      nlinarith only [sq_nonneg (u^2*g x-v^2*h x),
        mul_le_mul_of_nonneg_left (point x) (sq_nonneg (u*v))]
    have b := integral_mono (fi.const_mul (2*u*v))
      ((gi.const_mul (u^2)).add (hi.const_mul (v^2))) le
    simp only [Pi.add_apply,integral_add (gi.const_mul (u^2)) (hi.const_mul (v^2)),
      integral_const_mul] at b
    apply le_of_mul_le_mul_left _ pos
    dsimp [u,v] at b ⊢
    linarith only [b]

/-- Adjacent-coefficient interpolation on the actual positive-weight support.
The input f includes the corrected density, as do both pointwise bounds. -/
theorem adjacent {N : Side} (a β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (e : Site N ≃ Fin (N.val^4)) (n : ℕ) (even : N.val = 2*n)
    (ha : 0 < a) (Z : ℂ[X]) (vac : HaarLaw a β b sym e [] [] (fun _ => 1) Z)
    (k : ℕ) (f : supportSet β b → ℝ) (fi : Integrable f (supportMeasure β b))
    (fn : ∀ U, 0 ≤ f U)
    (point : ∀ U, f U ^ 2 ≤ weightedCoeff β b (spectralWeight β b e k) U *
      weightedCoeff β b (spectralWeight β b e (k+2)) U) :
    (∫ U, f U ∂supportMeasure β b) ≤ Real.sqrt (‖Z.coeff k‖ * ‖Z.coeff (k+2)‖) := by
  have z := spectral_vacuum a β b sym e n even ha Z vac
  rw [(z k).2.2, (z (k+2)).2.2]
  exact geometric _ f _ _ fi (z k).1 (z (k+2)).1 fn
    (weighted_nonneg β b _ (spectral_nonneg β b sym e n even k))
    (weighted_nonneg β b _ (spectral_nonneg β b sym e n even (k+2))) point

variable {N : Side} (a β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (e : Site N ≃ Fin (N.val^4)) (es os : List (Tag N)) (n : ℕ) (even : N.val = 2*n)
    (ha : 0 < a) (bal : es.length = os.length)

include even bal
/-- The mass-one normalization proves bounded measurability of any balanced
minor, including on all singular fields. It is used as an algebraic test. -/
theorem minor_good : boundedMeasurable (minorAt (experiment a β b sym e) es os) := by
  let d := experiment a β b sym e
  let L := Contact1655.layout (N.val^4)
  obtain ⟨P,law⟩ := integrateContact d L 1 1 es os (fun _ => 1) ((space β b).const 1)
  have eq (U : supportSet β b) : 1 * value d 1 1 es os U 1 = minorAt d es os U := by
    have id : poly d L 1 1 es os U = Polynomial.C (minorAt d es os U) *
        Actual1655.Spectral.vacuumPoly e U.val := by
      ext k
      rw [Polynomial.coeff_C_mul,coeffBalanced d L 1 1 es os (one_mul _) bal]
      exact congrArg (minorAt d es os U * ·)
        (congrArg (fun p : ℂ[X] => p.coeff k) (spectral_poly β b sym e n even U))
    rw [one_mul,← evalPoly d L, id,Polynomial.eval_mul,Polynomial.eval_C,
      Actual1655.Spectral.vacuum_eval e U.val (support_cap β b sym U.val U.property) n even,
      Actual1655.Spectral.vacuum_one e U.val n even,mul_one]
  have h := law.integral.atMass 1
  simp only [eq] at h
  exact h

include ha

theorem weighted_moment (Z : ℂ[X]) (vac : HaarLaw a β b sym e [] [] (fun _ => 1) Z)
    (k r : ℕ) (target : ℂ) (F : Set (supportSet β b)) (hF : MeasurableSet F)
    (G B : ℝ) (hg : 0 ≤ G)
    (good : ∀ U ∉ F, ‖minorAt (experiment a β b sym e) es os U - target‖^r ≤ G)
    (bad : ∀ U ∈ F, ‖minorAt (experiment a β b sym e) es os U - target‖^r ≤ B) :
    let w := weightedCoeff β b (spectralWeight β b e k)
    let q := fun U => ‖minorAt (experiment a β b sym e) es os U - target‖^r * w U
    Integrable q (supportMeasure β b) ∧
    (∫ U, q U ∂supportMeasure β b) ≤
      G * ‖Z.coeff k‖ + B * ∫ U, F.indicator w U ∂supportMeasure β b := by
  have z := spectral_vacuum a β b sym e n even ha Z vac k
  have m := (minor_good a β b sym e es os n even bal).1
  rw [z.2.2]
  exact split_cost _ _ z.1 (weighted_nonneg β b _ (spectral_nonneg β b sym e n even k))
    _ (((m.sub measurable_const).norm).pow_const r) (fun _ => pow_nonneg (norm_nonneg _) _)
    F hF G B hg good bad

end Moment1655
