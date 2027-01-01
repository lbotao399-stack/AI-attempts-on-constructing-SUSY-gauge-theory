import ChargeLimit.VacuumRate

/-! Joint and both iterated Schur limits of the full massless density in fixed volume. -/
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

theorem joint (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A) :
    Tendsto (fun p : ℝ × ℝ => cost p.1 c (P p.2) / p.2^2)
      punctured (𝓝 (Tree.effective A/4)) := by
  have hs : Tendsto Prod.snd punctured (𝓝[≠] (0:ℝ)) := tendsto_snd
  have hv := (Model.agree hc hP k).1.sub
    ((scaling.comp (large.mono_left puncture)).mul ((variation hc hP k).comp hs))
  rw [zero_mul,sub_zero] at hv
  apply hv.congr'
  exact ((small.mono_left puncture).eventually (split hc k)).mono fun p h => (h p.1).symm

theorem reversed (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A) :
    Tendsto (fun β => coefficient β c P) atTop (𝓝 (Tree.effective A/4)) := by
  have hv := (Model.agree hc hP k).2.1.sub (scaling.mul_const (curvature (opposite N) P))
  rw [zero_mul,sub_zero] at hv
  exact hv.congr' ((eventually_gt_atTop 0).mono fun _ h => (exact_coefficient hc hP k h).symm)

theorem ordered (hc : IsCutoff c) (k : Tangent P A) :
    Tendsto (fun t => limUnder atTop (fun β => cost β c (P t) / t^2))
      (𝓝[≠] 0) (𝓝 (Tree.effective A / 4)) := by
  apply (Optimum.minimum_limit k).congr'
  exact (inner hc k).mono fun _ h => h.limUnder_eq.symm

theorem agree (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A) :
    Tendsto (fun p : ℝ × ℝ => cost p.1 c (P p.2) / p.2^2)
      punctured (𝓝 (Tree.effective A/4)) ∧
    Tendsto (fun β => coefficient β c P) atTop (𝓝 (Tree.effective A/4)) ∧
    Tendsto (fun t => limUnder atTop (fun β => cost β c (P t) / t^2))
      (𝓝[≠] 0) (𝓝 (Tree.effective A/4)) :=
  ⟨joint hc hP k,reversed hc hP k,ordered hc k⟩

theorem integrated (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A) :
    Tendsto (fun p : ℝ × ℝ =>
      ((4/p.1) * (Real.log (Signed.density p.1 c (1:GaugeField N)) -
        Real.log (Signed.density p.1 c (P p.2)))) / p.2^2)
      ((atTop : Filter ℝ) ×ˢ 𝓝[≠] (0:ℝ))
      (𝓝 ((∑ a, Whitney.schur (A a)) / 4)) :=
  joint hc hP k

end Vacuum

end ChargeLimit.Thermal
