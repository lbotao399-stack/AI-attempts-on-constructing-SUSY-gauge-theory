import SectorGap.Concentration

/-!
# Existence needs fewer moments than an almost-everywhere conclusion

If a single non-Gaussian sector will do, compare the mean of the
four-point function directly with the products of pair means. Only
the six pairs need second-moment controls. No eighth moment is used.
-/

noncomputable section

open scoped Topology
open Filter MeasureTheory

namespace SectorGap

variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} [IsProbabilityMeasure μ]

namespace ReflectionEstimate

variable {X Y : ℕ → Λ → ℂ} {c d : ℂ} (x : ReflectionEstimate μ X c) (y : ReflectionEstimate μ Y d)

include x y in
theorem product :
    (∀ q, Integrable (fun a => X q a * Y q a) μ) ∧
    Tendsto (fun q => ∫ a, X q a * Y q a ∂μ) atTop (𝓝 (c * d)) := by
  let E (q : ℕ) (a : Λ) := (c - X q a) * (d - Y q a)
  let B (q : ℕ) (a : Λ) := ‖c - X q a‖ ^ 2 + ‖d - Y q a‖ ^ 2
  have le (q a) : ‖E q a‖ ≤ B q a := by
    rw [show E q a = (c - X q a) * (d - Y q a) from rfl, norm_mul]
    unfold B
    nlinarith [sq_nonneg (‖c - X q a‖ - ‖d - Y q a‖),
      sq_nonneg ‖c - X q a‖, sq_nonneg ‖d - Y q a‖]
  have b (q) : Integrable (B q) μ := (x.error q).add (y.error q)
  have e (q) : Integrable (E q) μ :=
    (b q).mono' (((integrable_const c).sub (x.integrable q)).aestronglyMeasurable.mul
      ((integrable_const d).sub (y.integrable q)).aestronglyMeasurable) (Eventually.of_forall (le q))
  have z : Tendsto (fun q => ∫ a, E q a ∂μ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have l : Tendsto (fun q => ∫ a, B q a ∂μ) atTop (𝓝 0) := by
      simp only [B, integral_add (x.error _) (y.error _)]
      simpa using x.variance.add y.variance
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
      (fun _ => norm_nonneg _) fun q =>
        (norm_integral_le_integral_norm _).trans (integral_mono (e q).norm (b q) (le q))
  have eq (q) : (fun a => X q a * Y q a) =
      fun a => E q a + c * Y q a + d * X q a - c * d := by
    funext a
    dsimp only [E]
    ring
  constructor
  · intro q
    rw [eq q]
    exact (((e q).add ((y.integrable q).const_mul c)).add ((x.integrable q).const_mul d)).sub
      (integrable_const _)
  · have l := ((z.add (y.first.const_mul c)).add (x.first.const_mul d)).sub
      (tendsto_const_nhds (x := c * d))
    rw [show 0 + c * d + d * c - c * d = c * d by ring] at l
    refine l.congr fun q => ?_
    have u := (y.integrable q).const_mul c
    have v := (x.integrable q).const_mul d
    rw [eq q, integral_sub (((e q).add'' u).add'' v) (integrable_const (c * d)),
      integral_add ((e q).add'' u) v, integral_add (e q) u, integral_const_mul, integral_const_mul]
    simp [integral_const, measureReal_def]

end ReflectionEstimate

/-- Nonzero fourth defect on every conull set in the sense of existence
of an index in that set failing the fourth-order identity. -/
theorem one_exception {Y : Fin 7 → ℕ → Λ → ℂ} {c : Fin 7 → ℂ}
    (pairs : ∀ i, i ≠ 0 → ReflectionEstimate μ (Y i) (c i))
    (four : Tendsto (fun q => ∫ a, Y 0 q a ∂μ) atTop (𝓝 (c 0))) (d : defect c ≠ 0)
    {Gaussian Good : Λ → Prop}
    (test : ∀ᵐ a ∂μ, Gaussian a → ∀ q, defect (fun i => Y i q a) = 0)
    (full : ∀ᵐ a ∂μ, Good a) : ∃ a, Good a ∧ ¬ Gaussian a := by
  by_contra! all
  obtain ⟨i₁, l₁⟩ := (pairs 1 (by decide)).product (pairs 2 (by decide))
  obtain ⟨i₂, l₂⟩ := (pairs 3 (by decide)).product (pairs 4 (by decide))
  obtain ⟨i₃, l₃⟩ := (pairs 5 (by decide)).product (pairs 6 (by decide))
  apply d
  apply sub_eq_zero.mpr
  apply tendsto_nhds_unique four
  refine ((l₁.add l₂).add l₃).congr fun q => ?_
  rw [← integral_add (i₁ q) (i₂ q), ← integral_add ((i₁ q).add'' (i₂ q)) (i₃ q)]
  apply integral_congr_ae
  filter_upwards [full, test] with a ha h
  exact (sub_eq_zero.mp (h (all a ha) q)).symm

end SectorGap

#print axioms SectorGap.ReflectionEstimate.product
#print axioms SectorGap.one_exception
