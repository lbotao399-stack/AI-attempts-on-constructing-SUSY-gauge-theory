import Paper.Physical
import Paper.Variation

/-! # The finite integrals with a sharp gauge cutoff

The allowed set can include its boundary. The support criterion
uses regularity only there and positivity near the trivial field. -/

namespace Paper.Occupied
open Matrix YM.CF YM.CF.Lat YM.CF.SU YM.CF.Fock YM.CF.Index.Section
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

open MeasureTheory Filter
open scoped Topology
variable (w : GaugeField (N*2) → ℝ)

/-- A bounded measurable gauge density supported on regular configurations
may have a jump at the cutoff. No differentiation of the mask is used. -/
theorem masked_integrable (hw : Measurable w) (b : ∃ C, ∀ U, ‖w U‖ ≤ C)
    (r : ∀ U, w U ≠ 0 → Regular (fermionLinks U))
    {O : GaugeField (N*2) → Grassmann N} (h : Tame O) :
    Integrable (fun U => (w U : ℂ) *
      berezin (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) * O U))
      (gaugeMeasure (N*2)) := by
  have c : Measurable fun U => (w U : ℂ) := Complex.continuous_ofReal.measurable.comp hw
  have a : ∃ C, ∀ U, ‖(w U : ℂ)‖ ≤ C := by simpa using b
  obtain ⟨m,C,t⟩ := tame_scalar
    ((((tame_gaussian (masked_entry (form_continuous (opposite N)))).mul h).map berezinOn).smul c a)
  apply (Integrable.of_bound m.aestronglyMeasurable C
    (ae_of_all (gaugeMeasure (N*2)) t)).congr
  refine ae_of_all _ fun U => ?_
  change (w U : ℂ) * berezinOn (gaussianOn (masked (pairForm (opposite N)) U) * O U) = _
  by_cases z : w U = 0
  · simp [z]
  rw [masked_eq _ (r U z)]
  rfl

theorem masked_vacuum (r : ∀ U, w U ≠ 0 → Regular (fermionLinks U)) (U : GaugeField (N*2)) :
    (w U : ℂ) * berezin (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U))) =
    (w U : ℂ) * gluinoIntegral (opposite N) (fermionLinks U) 0 0 * massIntegral N := by
  by_cases z : w U = 0
  · simp [z]
  have h := gluino_berezin (opposite N) _ (r U z) 0
  rw [massless] at h
  rw [h,mul_assoc]

theorem masked_vacuum_integrable (hw : Measurable w) (b : ∃ C, ∀ U, ‖w U‖ ≤ C)
    (r : ∀ U, w U ≠ 0 → Regular (fermionLinks U)) :
    Integrable (fun U => (w U : ℂ) * gluinoIntegral (opposite N) (fermionLinks U) 0 0)
      (gaugeMeasure (N*2)) := by
  have a := masked_integrable w hw b r (tame_const (1 : Grassmann N))
  simp only [mul_one] at a
  apply (a.div_const (massIntegral N)).congr
  exact ae_of_all _ fun U => (div_eq_iff mass_ne).mpr (masked_vacuum w r U)

/-- Positivity needs a neighborhood of the trivial field, and no
continuity of the density at its hard boundary. -/
theorem masked_positive (hw : Measurable w) (b : ∃ C, ∀ U, ‖w U‖ ≤ C)
    (r : ∀ U, w U ≠ 0 → Regular (fermionLinks U))
    (h : ∀ U, 0 ≤ w U) (p : ∀ᶠ U in 𝓝 (trivialField (N*2)), w U ≠ 0) :
    0 < ∫ U, (w U : ℂ) * gluinoIntegral (opposite N) (fermionLinks U) 0 0
      ∂gaugeMeasure (N*2) := by
  let f := fun U => w U * (gluinoIntegral (opposite N) (fermionLinks U) 0 0).re
  have n (U) : 0 ≤ f U := by
    by_cases z : w U = 0
    · simp [f,z]
    exact mul_nonneg (h U) (Complex.le_def.mp (gluino_nonneg (opposite N) _ (r U z))).1
  have e (U) : (w U : ℂ) * gluinoIntegral (opposite N) (fermionLinks U) 0 0 = (f U : ℂ) := by
    by_cases z : w U = 0
    · simp [f,z]
    have t := Complex.conj_eq_iff_re.mp (gluino_real (opposite N) _ (r U z) 0)
    unfold f
    rw [Complex.ofReal_mul,t]
  have a : Integrable f (gaugeMeasure (N*2)) := by
    apply (masked_vacuum_integrable w hw b r).re.congr
    exact ae_of_all _ fun U => congrArg Complex.re (e U)
  have u : {U : GaugeField (N*2) | Regular (fermionLinks U)} ∈ 𝓝 (trivialField (N*2)) :=
    mem_of_superset p fun U hu => r U hu
  have t : ContinuousAt (fun U => (gluinoIntegral (opposite N) (fermionLinks U) 0 0).re)
      (trivialField (N*2)) :=
    Complex.continuous_re.continuousAt.comp
      (((integral_continuous _ 0 0).comp links_continuous.continuousOn fun _ g => g).continuousAt u)
  have z := t.eventually (lt_mem_nhds (show 0 <
      (gluinoIntegral (opposite N) (fermionLinks (trivialField (N*2))) 0 0).re by
    rw [links_trivial]
    exact (Complex.lt_def.mp (gluino_free (opposite N))).1))
  have s : Function.support f ∈ 𝓝 (trivialField (N*2)) := by
    filter_upwards [p,z] with U hu hz
    exact mul_ne_zero hu (ne_of_gt hz)
  have v := (integral_pos_iff_support_of_nonneg n a).mpr (Measure.measure_pos_of_mem_nhds _ s)
  simp_rw [e]
  rw [integral_complex_ofReal]
  exact_mod_cast v

/-- A continuous real action restricted to a closed allowed set.
Each test is checked on the same mask, including its boundary. -/
theorem hard_data (s : Set (GaugeField (N*2))) (hs : IsClosed s)
    (u : s ∈ 𝓝 (trivialField (N*2))) (F : GaugeField (N*2) → ℝ) (a : Continuous F) :
    let w := s.indicator (fun U => Real.exp (-F U))
    Measurable w ∧ (∃ C, ∀ U, ‖w U‖ ≤ C) ∧ (∀ U, 0 ≤ w U) ∧
      (∀ᶠ U in 𝓝 (trivialField (N*2)), w U ≠ 0) ∧ ∀ U, w U ≠ 0 ↔ U ∈ s := by
  intro w
  have t : Continuous fun U => Real.exp (-F U) := a.neg.rexp
  have h (U) : w U ≠ 0 ↔ U ∈ s := by
    by_cases p : U ∈ s
    · simp [w,p,Real.exp_ne_zero]
    simp [w,p]
  refine ⟨t.measurable.indicator hs.measurableSet,?_,?_,?_,h⟩
  · obtain ⟨C,c⟩ := isCompact_univ.exists_bound_of_continuousOn t.continuousOn
    refine ⟨max C 0,fun U => ?_⟩
    by_cases p : U ∈ s
    · unfold w
      rw [Set.indicator_of_mem p]
      exact (c U (Set.mem_univ _)).trans (le_max_left _ _)
    rw [not_iff_not.mpr (h U).symm,not_ne_iff] at p
    rw [p,norm_zero]
    exact le_max_right _ _
  · exact fun U => Set.indicator_nonneg (fun V _ => (Real.exp_pos _).le) U
  · exact (mem_of_superset u fun U hu => (h U).mpr hu)

theorem hard_integral (s : Set (GaugeField (N*2))) (hs : IsClosed s)
    (u : s ∈ 𝓝 (trivialField (N*2))) (F : GaugeField (N*2) → ℝ) (a : Continuous F)
    (r : ∀ U ∈ s, Regular (fermionLinks U))
    {O : GaugeField (N*2) → Grassmann N} (h : Tame O) :
    let w := s.indicator (fun U => Real.exp (-F U))
    Integrable (fun U => (w U : ℂ) *
      berezin (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) * O U))
      (gaugeMeasure (N*2)) ∧
    0 < ∫ U, (w U : ℂ) * gluinoIntegral (opposite N) (fermionLinks U) 0 0
      ∂gaugeMeasure (N*2) := by
  intro w
  obtain ⟨m,b,n,p,z⟩ := hard_data s hs u F a
  have t : ∀ U, w U ≠ 0 → Regular (fermionLinks U) := fun U j => r U ((z U).mp j)
  exact ⟨masked_integrable w m b t h,masked_positive w m b t n p⟩

end
end Paper.Occupied
