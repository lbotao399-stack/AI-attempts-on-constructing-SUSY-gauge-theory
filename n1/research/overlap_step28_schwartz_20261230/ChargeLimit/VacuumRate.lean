import ChargeLimit.VacuumSecant

/-! The scaled cold log ratio for the full positive coarse marginal, with the Pfaffian term retained. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Vacuum
open Laplace (point Ambient)
open Tree (Tangent)
open Model (Smooth)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {V : GaugeField N}

def cost (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) :=
  (4/β) * (Real.log (Signed.density β c (1:GaugeField N)) - Real.log (Signed.density β c V))

def coefficient (β : ℝ) (c : SU2 → ℝ) (P : ℝ → GaugeField N) :=
  limUnder (𝓝[≠] (0:ℝ)) (fun t => cost β c (P t) / t^2)

lemma split (hc : IsCutoff c) (k : Tangent P A) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ β : ℝ,
      cost β c (P t) / t^2 = rate β c (P t) / t^2 - (4/β) * secant P t := by
  have hv := (near hc k).self_of_nhds
  have hg := (Model.positive hc k).self_of_nhds
  rw [k.cold] at hv hg
  filter_upwards [near hc k,Model.positive hc k] with t ht h β
  rw [cost,rate,Signed.density,Signed.density,
    Real.log_mul (hg β).ne' hv.ne',Real.log_mul (h β).ne' ht.ne',secant,logPf,logPf]
  ring

theorem fixed_temperature (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A) (hb : 0 < β) :
    Tendsto (fun t => cost β c (P t) / t^2) (𝓝[≠] 0)
      (𝓝 (Model.coefficient β c P - (4/β) * curvature (opposite N) P)) := by
  apply ((Model.fixed_temperature hc hP k hb).sub ((variation hc hP k).const_mul (4/β))).congr'
  exact ((split hc k).filter_mono nhdsWithin_le_nhds).mono fun _ h => (h β).symm

theorem exact_coefficient (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A) (hb : 0 < β) :
    coefficient β c P = Model.coefficient β c P - (4/β) * curvature (opposite N) P :=
  (fixed_temperature hc hP k hb).limUnder_eq

lemma scaling : Tendsto (fun β : ℝ => 4/β) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

theorem inner (hc : IsCutoff c) (k : Tangent P A) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ),
      Tendsto (fun β => cost β c (P t) / t^2) atTop (𝓝 (Optimum.minimum (P t) / t^2)) := by
  filter_upwards [Laplace.inner hc k,(split hc k).filter_mono nhdsWithin_le_nhds] with t ht h
  have hv := ht.2.sub (scaling.mul_const (secant P t))
  rw [zero_mul,sub_zero] at hv
  exact hv.congr fun β => (h β).symm

end Vacuum

end ChargeLimit.Thermal
