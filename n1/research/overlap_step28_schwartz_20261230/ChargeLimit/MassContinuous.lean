import ChargeLimit.MassDensity

/-! The cutoff may vanish on singular links. Bound the product there
by the Wilson density before integrating over the compact gauge space. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor Contact ChargeLimit.Finite Ordered MeasureTheory Filter
open scoped Topology SchwartzMap
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}

variable {m : ℝ}

lemma dominated (hc : IsCutoff c) (hm : m ∈ Set.Icc (0:ℝ) 1) (U : GaugeField (N*2)) :
    marginal β c m U ≤ wilsonWeight β c U :=
  (marginal_mono hc hm.1 hm.2 le_rfl U).trans_eq (marginal_one _ _ _)

theorem continuous_marginal (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (hm : m ∈ Set.Icc (0:ℝ) 1) :
    Continuous (marginal (N:=N) β c m) := by
  rw [continuous_iff_continuousAt]
  intro U
  by_cases h : wilsonWeight β c U = 0
  · have hh : marginal β c m U = 0 := by simp [marginal,h]
    have hw : Tendsto (wilsonWeight β c) (𝓝 U) (𝓝 0) :=
      h ▸ (wilsonFamily N β hc).continuous.continuousAt (x:=U)
    rw [ContinuousAt,hh]
    exact squeeze_zero (marginal_nonneg hc m) (dominated hc hm) hw
  have t : ∀ᶠ V : GaugeField (N*2) in 𝓝 U, Paper.Regular (fermionLinks V) :=
    (((wilsonFamily N β hc).continuous.continuousAt (x:=U)).eventually_ne h).mono
      fun V hV => (wilsonFamily N β hc).regular V hV
  exact (wilsonFamily N β hc).continuous.continuousAt.mul
    (((integral_continuous (opposite N) m 0).comp links_continuous.continuousOn
      fun _ hV => hV).continuousAt t).norm

lemma integrable_marginal (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (hm : m ∈ Set.Icc (0:ℝ) 1) :
    Integrable (marginal (N:=N) β c m) (gaugeMeasure (N*2)) :=
  (continuous_marginal N β hc hm).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def partition (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (m : ℝ) :=
  ∫ U, marginal β c m U ∂gaugeMeasure (N*2)

theorem partition_continuous (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    ContinuousOn (partition N β c) (Set.Icc 0 1) := by
  refine continuousOn_of_dominated (F:=marginal β c)
    (fun _ hm => (integrable_marginal N β hc hm).aestronglyMeasurable) ?_
      (pure_integrable N β hc) (Eventually.of_forall fun U => ?_)
  · intro m hm
    exact Eventually.of_forall fun U => by
      rw [Real.norm_of_nonneg (marginal_nonneg hc m U)]
      exact dominated hc hm U
  exact (continuous_const.mul (gluino_continuous (opposite N) (fermionLinks U) 0).norm).continuousOn

end ChargeLimit.MassBound
