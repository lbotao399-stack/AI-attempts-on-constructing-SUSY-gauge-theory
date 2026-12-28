import PairAngles

/-!
# The sum of the two ordered products with one odd insertion

Polarization of the ordered square keeps both terms, with no commutation
of the fields. A common polynomial bound for the two parity components
gives the norm limit on every band.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    (C : MultipletChart Z₀ F)

theorem full_product_limit (v : V) (x : FourMomentum) (hx : x.1 ≠ 0) (d : ℝ) :
    Tendsto (ordered_pair C v x d) atTop (𝓝 (separated_pair C v x d)) := by
  let A := Z₀.fields.form (C.label false v)
  let B := Z₀.fields.form (C.label true v)
  have hh : ∃ D, Tendsto (middle_product J (C.full v) x d) atTop (𝓝 D) := by
    refine middle_limit _ _ hx ?_ (max (fieldDegree A) (fieldDegree B))
      (add_nonneg (fieldConstant_nonneg A) (fieldConstant_nonneg B)) ?_
    · intro a b hab
      rw [C.split,C.split v a,mul_add,add_mul]
      exact congrArg₂ (· + ·) (physicalPoint_nested A hab 0) (physicalPoint_nested B hab 0)
    intro e he
    rw [C.split,add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((physicalPoint_bound A he 0).trans ?_)
      ((physicalPoint_bound B he 0).trans ?_))
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith : 1 ≤ 1+e) (le_max_left _ _)) (fieldConstant_nonneg A)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1+e) (le_max_right _ _)) (fieldConstant_nonneg B)
  obtain ⟨D,h⟩ := hh
  have a : Tendsto (ordered_pair C v x d) atTop
      (𝓝 (J.read (external_wave x d) * D * J.read (external_wave x d))) :=
    (tendsto_const_nhds.mul h).mul tendsto_const_nhds
  rwa [separated_pair,a.limUnder_eq]

def ordered_mixed (C : MultipletChart Z₀ F) (v w : V) (x : FourMomentum) (d e : ℝ) :=
  ordered_pair C (v+w) x d e - ordered_pair C v x d e - ordered_pair C w x d e

def separated_mixed (C : MultipletChart Z₀ F) (v w : V) (x : FourMomentum) (d : ℝ) :=
  separated_pair C (v+w) x d - separated_pair C v x d - separated_pair C w x d

def angular_mixed (C : MultipletChart Z₀ F) (v w : V) (d t : ℝ) (a : Momentum) :=
  separated_mixed C v w (pair_position t a) d

theorem mixed_limit (v w : V) (x : FourMomentum) (hx : x.1 ≠ 0) (d : ℝ) :
    Tendsto (ordered_mixed C v w x d) atTop (𝓝 (separated_mixed C v w x d)) :=
  ((full_product_limit C (v+w) x hx d).sub (full_product_limit C v x hx d)).sub
    (full_product_limit C w x hx d)

theorem mixed_measurable (v w : V) (d t : ℝ) :
    AEStronglyMeasurable (angular_mixed C v w d t) direction_law := by
  apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℝ)
    (f := fun e a => ordered_mixed C v w (pair_position t a) d e)
  · intro e
    have h := ((ordered_continuous C (v+w) d e).sub (ordered_continuous C v d e)).sub
      (ordered_continuous C w d e)
    exact (h.stronglyMeasurable.comp_measurable (position_measurable t)).aestronglyMeasurable
  filter_upwards [time_separation t] with a ha
  exact mixed_limit C v w _ ha d

#print axioms XuGap.EnergyUnits.full_product_limit
#print axioms XuGap.EnergyUnits.mixed_limit
#print axioms XuGap.EnergyUnits.mixed_measurable
end EnergyUnits
end XuGap
