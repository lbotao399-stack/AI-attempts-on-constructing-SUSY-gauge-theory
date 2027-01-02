import BareBound.Retained

/-! The vacuum on the original links and its retained marginal use the same normalization. There is no division by a pointwise Pfaffian. -/
namespace XuGap.BareBound
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator
variable {l p k : ℕ} [NeZero l] [NeZero p]
    (σ : Site p → Equiv.Perm (Fin 4)) (odd : l = 2*(l/2)+1)
    (β m : ℝ) (F : Config (l*p) → Fin k → Slot (l*p) → ℂ)
open TreePaths (edges slice haar retained)
open WeightedTree (partition)
open scoped ENNReal
variable (g : 2 ≤ l*p) (e : Even (l*p)) (h : 0 ≤ m) (hm : m ≤ 1)

def full (n : ℕ) [NeZero n] (β m : ℝ) := (linkMeasure n).withDensity
  (fun A => ENNReal.ofReal ((partition β m A).re / (denominator (n:=n) β m).re))

def marginal (l : ℕ) [NeZero l] :=
  (haar (retained (edges σ l))).withDensity (fun v => ENNReal.ofReal (density σ β m v))

theorem density_measurable (l : ℕ) [NeZero l] :
    Measurable (density (l:=l) σ β m) :=
  (Complex.measurable_re.comp ((WeightedTree.partition_measurable β m).comp
    (TreePaths.slice_measurable _))).div_const _

include odd g e h hm in
theorem probability : IsProbabilityMeasure (marginal σ β m l) := by
  constructor
  rw [marginal,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (density_integrable σ odd β m)
      (Filter.Eventually.of_forall (density_nonneg σ β m g e h hm)),
    density_one σ odd β m g e h hm, ENNReal.ofReal_one]

theorem change_measure {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (a : MeasurePreserving f μ ν)
    {u : X → ℝ≥0∞} {v : Y → ℝ≥0∞} (b : Measurable v) (r : ∀ x, u x = v (f x)) :
    MeasurePreserving f (μ.withDensity u) (ν.withDensity v) := by
  refine ⟨a.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply a.measurable hs,withDensity_apply _ (a.measurable hs),
    withDensity_apply _ hs]
  simp_rw [r]
  exact (a.restrict_preimage hs).lintegral_comp b

end
end XuGap.BareBound
#print axioms XuGap.BareBound.full
#print axioms XuGap.BareBound.marginal
#print axioms XuGap.BareBound.density_measurable
#print axioms XuGap.BareBound.probability
#print axioms XuGap.BareBound.change_measure
