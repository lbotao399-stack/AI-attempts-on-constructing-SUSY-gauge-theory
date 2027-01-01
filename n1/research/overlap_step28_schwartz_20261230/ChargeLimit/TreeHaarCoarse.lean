import ChargeLimit.TreeHaarDensity

/-! Exact coarse integral with the original Gaussian and all signs for arbitrary tame coarse marks. -/
noncomputable section
open Paper MeasureTheory Set
open scoped Topology Classical
namespace ChargeLimit.TreeHaar
open Whitney (Bit root node lo hi)
open Forest (Anchored Fixed Branch lift reduce top)
open Haar (Edge Links law)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {b : Bit}
variable {U W : GaugeField (N*2)} {V : GaugeField N}

variable {F : Links (Free N)}

variable {G : Links (Child N)}

variable {c : SU2 → ℝ} {β : ℝ}

def functional (β : ℝ) (c : SU2 → ℝ) (B : GaugeField N → Grassmann N) : ℂ :=
  ∫ V, (density β c V : ℂ) * berezinOn (Push.G (opposite N) V * B V) ∂gaugeMeasure N

theorem observable (β : ℝ) (hc : IsCutoff c) {B : GaugeField N → Grassmann N} (h : Tame B) :
    latticeIntegral β c (fun U => B (fermionLinks U)) = functional β c B := by
  have hi : Invariant (fun U : GaugeField (N*2) => B (fermionLinks U)) :=
    fun U => congrArg B (Forest.product U)
  have hb : Tame (fun U : GaugeField (N*2) => B (fermionLinks U)) :=
    Push.compose h links_continuous.measurable
  rw [numerator β hc (Equation.raw_tame _ _ hb) hi,functional]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  simp only [integrand,pairForm,product,integral_mul_const,integral_complex_ofReal]
  rfl

theorem vacuum (β : ℝ) (hc : IsCutoff c) (N : ℕ+) :
    latticeIntegral (N:=N) β c (fun _ => 1) = functional (N:=N) β c (fun _ => 1) :=
  observable β hc (B:=fun _ : GaugeField N => (1 : Grassmann N)) (tame_const _)

theorem nonvanishing (β : ℝ) (hc : IsCutoff c) (N : ℕ+) :
    functional (N:=N) β c (fun _ => 1) ≠ 0 := by
  rw [← vacuum β hc]
  exact Finite.denominator_ne β hc

end ChargeLimit.TreeHaar
