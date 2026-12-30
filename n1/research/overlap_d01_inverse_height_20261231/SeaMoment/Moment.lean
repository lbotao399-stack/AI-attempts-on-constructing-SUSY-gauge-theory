import SeaMoment.Unbounded

/-! Inverse second moment and the height tail at any lower sea mass, including the original zero. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMoment

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
variable (r : FixedRegulator) {x y : ℝ} (hx : 0 ≤ x) (h : x < y) (hy : y ≤ 1)

def small (b : ℝ) := {c : ℝ | c^2 ≤ b^2}

theorem small_meas (b : ℝ) : MeasurableSet (small b) :=
  measurableSet_le (measurable_id.pow_const 2) measurable_const

theorem read_support (hx : 0 ≤ x) (hu : x ≤ 1) :
    ∀ᵐ c ∂readings r x, c ∈ Set.Ioo (0:ℝ) 1 := by
  rcases hx.eq_or_lt with e|e
  · subst x; rw [at_zero]; exact endpoint_support r
  rw [readings,dif_pos ⟨e,hu⟩]
  exact height_support (tuned_rho r x e hu)

include hx h hy

theorem discounted :
    Integrable (fun c : ℝ => discount c / c^2) (readings r x) ∧
      (∫ c, discount c / c^2 ∂readings r x) ≤ allowance r x y := by
  have b (c : ℝ) : discount c / c^2 * c^2 ≤ 1 * discount c := by
    rw [one_mul]
    by_cases e : c = 0
    · rw [e]; simpa using (discount_pos 0).le
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 e)]
  simpa only [one_mul] using all_prices r hx h hy
    (v:=fun c => discount c / c^2) (discount_measurable.div (measurable_id.pow_const 2))
    (fun c => div_nonneg (discount_pos c).le (sq_nonneg _)) b

theorem inverse_second :
    Integrable (fun c : ℝ => (c^2)⁻¹) (readings r x) ∧
      (∫ c, (c^2)⁻¹ ∂readings r x) ≤ allowance r x y +
        3 / 2 * (readings r x).real Set.univ := by
  haveI := readings_finite r x
  obtain ⟨i,u⟩ := discounted r hx h hy
  have j : Integrable (fun _ => (3/2:ℝ)) (readings r x) := integrable_const _
  have l (c : ℝ) : (c^2)⁻¹ ≤ discount c / c^2 + 3/2 := by
    by_cases e : c = 0
    · norm_num [e]
    rw [← one_div]
    have a : 0 < c^2 := sq_pos_of_ne_zero e
    rw [div_le_iff₀ a,add_mul,div_mul_cancel₀ _ a.ne']
    linarith only [show 1-3/2*c^2 ≤ discount c from le_max_right _ _]
  have k : Integrable (fun c : ℝ => (c^2)⁻¹) (readings r x) :=
    (i.add j).mono' ((measurable_id.pow_const 2).inv.aestronglyMeasurable) (Eventually.of_forall fun c => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (c^2)⁻¹)]
      exact l c)
  refine ⟨k,?_⟩
  have d := integral_mono k (i.add j) l
  simp only [Pi.add_apply] at d
  rw [integral_add i j,integral_const,smul_eq_mul,mul_comm _ (3/2:ℝ)] at d
  exact d.trans (by gcongr)

theorem small_window (b : ℝ) {E : Set ℝ} (he : MeasurableSet E) (sub : E ⊆ small b) :
    (readings r x).real E ≤ b^2 / discount b * allowance r x y := by
  let v : ℝ → ℝ := E.indicator (fun _ => 1)
  have l (c) : 0 ≤ v c := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have w (c) : v c * c^2 ≤ b^2 / discount b * discount c := by
    by_cases hc : c ∈ E
    · rw [show v c = 1 from Set.indicator_of_mem hc _,one_mul]
      have p : c^2 ≤ b^2 := sub hc
      exact p.trans (by
        conv_lhs => rw [← div_mul_cancel₀ (b^2) (discount_pos b).ne']
        exact mul_le_mul_of_nonneg_left (discount_mono p)
          (div_nonneg (sq_nonneg _) (discount_pos b).le))
    simp only [v,Set.indicator_of_not_mem hc,zero_mul]
    exact mul_nonneg (div_nonneg (sq_nonneg _) (discount_pos b).le) (discount_pos c).le
  have a := (all_prices r hx h hy (measurable_const.indicator he) l w).2
  rw [integral_indicator he,setIntegral_const,smul_eq_mul,mul_one] at a
  exact a

theorem vacuum_form :
    allowance r x y = 2 * (SeaZero.volume r y / SeaZero.volume r x - 1) /
      ((Fintype.card (Slot r.geometry.n) : ℝ) * (y^2 - x^2)) := by
  have v := vol_positive r hx (h.le.trans hy)
  have e : 0 < y^2 - x^2 := by nlinarith
  have helper (n z a u : ℝ) (hn : 0 < n) (hz : 0 < z) (hu : 0 < u) :
      16 * (a - z) / (u * (8 * n * z)) = 2 * (a / z - 1) / (n * u) := by
    field_simp
    ring
  exact helper _ _ _ _ (by positivity) v e

#print axioms XuGap.SeaMoment.small
#print axioms XuGap.SeaMoment.small_meas
#print axioms XuGap.SeaMoment.read_support
#print axioms XuGap.SeaMoment.discounted
#print axioms XuGap.SeaMoment.inverse_second
#print axioms XuGap.SeaMoment.small_window
#print axioms XuGap.SeaMoment.vacuum_form

end XuGap.SeaMoment
