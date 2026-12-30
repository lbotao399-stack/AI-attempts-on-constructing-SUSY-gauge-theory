import XuGap.WardTaperMoment

/-!
# A nonlinear comparison including the full gauge and profile densities
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.ActualU1SourceWellDefinedU01
open XuGap.WardImbalance
open MeasureTheory XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1AdmittedPolarityU01
namespace XuGap.WardTaper

variable {n : ℕ} [NeZero n] {β : ℝ}
  {a h : Slot n → ℝ} {T : Config n → Config n}
  {f D P : Config n → ℝ} {L : ℝ}

theorem tilted_le (a0 : ∀ i, 0 ≤ a i) (a1 : ∀ i, a i < 1) (hh : ∀ i, 0 < h i)
    (hg : ∀ U, gaugeDensity β U ≠ 0 →
      gaugeDensity β U ≤ Real.exp (-D U) * gaugeDensity β (T U))
    (hp : ∀ U, gaugeDensity β U ≠ 0 →
      expense (relative a h (overlap U-overlap (T U))) (diag h) / 4 ≤ P U)
    (hf : ∀ U, gaugeDensity β U ≠ 0 → f U ≤ D U - P U) (U : Config n) :
    Real.exp (f U) * density β a U ≤ density β (advance a h) (T U) := by
  by_cases hu : gaugeDensity β U = 0
  · rw [density,hu,zero_mul,mul_zero]
    exact density_nn _ _ _
  refine (mul_le_mul_of_nonneg_left (gain_signed a0 a1 hh hu (hg U hu) (hp U hu))
    (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  exact mul_le_of_le_one_left (density_nn _ _ _) (Real.exp_le_one_iff.mpr
    (by linarith [hf U hu]))

theorem link_moment {E : Type*} [Fintype E] {J : Slot n → E → ℝ} {C : ℝ} {d : Config n → E → ℝ}
    (e : Even n) (a0 : ∀ i, 0 ≤ a i) (a1 : ∀ i, a i < 1)
    (hh : ∀ i, 0 < h i) (h1 : ∀ i, h i ≤ 1)
    (hj : ∀ i e, 0 ≤ J i e) (hc : ∀ i j, ∑ e, J i e * J j e ≤ C)
    (hg : ∀ U, gaugeDensity β U ≠ 0 →
      gaugeDensity β U ≤ Real.exp (-D U) * gaugeDensity β (T U))
    (hx : ∀ U, gaugeDensity β U ≠ 0 → ∀ i j,
      ‖(overlap U-overlap (T U)) i j‖ ≤ ∑ e, J i e * J j e * d U e)
    (hf : ∀ U, gaugeDensity β U ≠ 0 → f U ≤ D U - kernelCost a h J (d U) C)
    (hm : Measurable f) (hi : Integrable (fun U => density β (advance a h) (T U)) (linkMeasure n))
    (hv : ∫ U, density β (advance a h) (T U) ∂linkMeasure n ≤ L * total β (advance a h)) :
    Integrable (fun U => Real.exp (f U)) (law β a) ∧
      ∫ U, Real.exp (f U) ∂law β a ≤ L * total β (advance a h) / total β a := by
  refine moment_bound e a0 hm hi (tilted_le a0 a1 hh hg ?_ hf) hv
  intro U hu
  have he := quadratic (relative a h (overlap U-overlap (T U))) (diag h)
    (right_energy _ (fun i => by rw [abs_of_pos (hh i)]; exact h1 i))
  rw [diag_energy] at he
  exact div_le_div_of_nonneg_right (he.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (weighted_relative hj hc (hx U hu) a1 hh) (by norm_num : (0:ℝ) ≤ 3)) _)) (by norm_num)

#print axioms XuGap.WardTaper.tilted_le
#print axioms XuGap.WardTaper.link_moment

end XuGap.WardTaper
