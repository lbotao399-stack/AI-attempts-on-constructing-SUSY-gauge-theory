import Su2Exchange.ProductLaw

/-! The nonlinear four-coordinate formula for every continuous insertion on the true compact fiber. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}


def gaugeChartWeight (β : ℝ) (V : Config n) (w : Remaining n → Four) :=
  radialWeight β w * boxWeight V w * gaugeDensity β (slice V (chartField V w))

omit [NeZero n] in
theorem radial_cont (β : ℝ) (n : ℕ) : Continuous (radialWeight (n:=n) β) :=
  continuous_finset_prod _ fun e _ => (prob_cont β).comp (continuous_apply e)

omit [NeZero n] in
theorem radial_pos (β : ℝ) (w : Remaining n → Four) : 0 ≤ radialWeight β w :=
  prod_nonneg fun e _ => prob_nonneg β (w e)

omit [NeZero n] in
theorem fields_cont (V : Config n) : Continuous (chartField V) :=
  continuous_pi fun e => (chartLink_continuous _).comp (continuous_apply e)

omit [NeZero n] in
theorem box_measurable (V : Config n) : Measurable (boxWeight V) := by
  unfold boxWeight
  apply univ.measurable_prod
  intro e _
  exact Measurable.ite
    (measurableSet_le ((measurable_pi_apply e).sub measurable_const).norm measurable_const)
    measurable_const measurable_const

theorem chart_measurable (β : ℝ) (V : Config n) : Measurable (gaugeChartWeight β V) :=
  ((radial_cont β n).measurable.mul (box_measurable V)).mul
    ((ActualU1GaugeContinuityU01.gaugeDensity_continuous β).comp
      ((slice_continuous V).comp (fields_cont V))).measurable

theorem push_test {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {a : Z → ℝ}
    (hm : Measurable a) (hp : ∀ x, 0 ≤ a x) {F : Z → ℂ} (hf : Measurable F)
    (hi : Integrable F (weighted μ a)) :
    Integrable (fun z => (a z:ℂ) * F z) μ ∧
    (∫ z, (a z:ℂ) * F z ∂μ) = ∫ z, F z ∂weighted μ a := by
  have hlt : ∀ᵐ z ∂μ, ENNReal.ofReal (a z) < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  constructor
  · apply (integrable_norm_iff ((hm.complex_ofReal.mul hf).aestronglyMeasurable)).mp
    have h := (integrable_withDensity_iff hm.ennreal_ofReal hlt).mp hi.norm
    exact h.congr (Eventually.of_forall fun z => by
      simp only [Pi.mul_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp z),
        ENNReal.toReal_ofReal (hp z),mul_comm])
  rw [weighted,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal hlt]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    dsimp only
    rw [ENNReal.toReal_ofReal (hp z),Complex.real_smul])

theorem chart_integral (β : ℝ) (V : Config n) {F : (Remaining n → SU2) → ℂ}
    (hF : Continuous F) :
    Integrable (fun w => (gaugeChartWeight β V w:ℂ) * F (chartField V w)) ∧
    (∫ w, (gaugeChartWeight β V w:ℂ) * F (chartField V w)) =
      ∫ y, (gaugeDensity β (slice V y):ℂ) * F y ∂productHaar (Remaining n) := by
  let G := fun y => (gaugeDensity β (slice V y):ℂ) * F y
  have hg : Continuous G := (Complex.continuous_ofReal.comp
      ((ActualU1GaugeContinuityU01.gaugeDensity_continuous β).comp (slice_continuous V))).mul hF
  have hi : Integrable G (productHaar (Remaining n)) := hg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace G)
  have H := vector_haar β n
  have h := push_test (radial_cont β n).measurable (radial_pos β)
    (hg.measurable.comp H.measurable) ((H.integrable_comp hi.aestronglyMeasurable).mpr hi)
  have hq : (fun w => (gaugeChartWeight β V w:ℂ) * F (chartField V w)) =
      (fun w => (radialWeight β w:ℂ) * (G ∘ vectorField) w) := by
    funext w
    rw [gaugeChartWeight,guarded_law,Complex.ofReal_mul,mul_assoc]
    rfl
  rw [hq]
  refine ⟨h.1,h.2.trans ?_⟩
  change _ = ∫ y, G y ∂productHaar (Remaining n)
  rw [← H.map_eq, integral_map H.measurable.aemeasurable hg.aestronglyMeasurable]
  rfl

end XuGap.Su2Construction.Exchange
end
