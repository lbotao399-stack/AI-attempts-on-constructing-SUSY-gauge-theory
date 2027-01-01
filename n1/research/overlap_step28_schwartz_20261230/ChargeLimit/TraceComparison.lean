import ChargeLimit.TraceSplit

/-! A cutoff comparison at fixed period with the full classical minimum cancelled. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Fluctuation

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Asymptotic (Phase gaussianMass dim)
open Chart.Coordinates (classical)
variable {L : Bounds c} (T : Control L)

open scoped ContDiff
open Chart.Coordinates (data)
open LocalHaar (Env entry)
open Thermal.Model (Fields)
open ThermalJet (Regular Moving Expansion changeLog)
variable {P : ℝ → GaugeField N} {A : Tree.Links N}

open Asymptotic.Gaussian (matrix determinant Axis basis)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ψ : X → GaugeField N} {a : X}

open Thermal (punctured)
variable {d : SU2 → ℝ}

theorem compare_cutoffs (K : Force.Collar c) (J : Force.Collar d) (A : Tree.Links N) :
    let P := Tree.lift A
    let w := (Tree.shift K - Tree.shift J) * Tree.effective A / 8
    Tendsto (fun β => β/4 * (Thermal.Model.coefficient β c P - Thermal.Model.coefficient β d P))
      atTop (𝓝 w) ∧
    Tendsto (fun β => β/4 * (Thermal.Vacuum.coefficient β c P - Thermal.Vacuum.coefficient β d P))
      atTop (𝓝 w) ∧
    Tendsto (fun p => p.1/4 * (Laplace.rate p.1 c (P p.2) - Laplace.rate p.1 d (P p.2)) / p.2^2)
      punctured (𝓝 w) ∧
    Tendsto (fun p => p.1/4 *
      (Thermal.Vacuum.cost p.1 c (P p.2) - Thermal.Vacuum.cost p.1 d (P p.2)) / p.2^2)
      punctured (𝓝 w) := by
  let P := Tree.lift A
  have h := shell_rays K A
  have g := shell_rays J A
  have he : (Tree.shift K - Tree.shift J) * Tree.effective A / 8 =
      (shell P + localShift K A) - (shell P + localShift J A) := by
    unfold localShift
    ring
  dsimp only
  rw [he]
  have hs := h.signed.sub g.signed
  have ht := h.total.sub g.total
  rw [sub_sub_sub_cancel_right] at hs ht
  refine ⟨(h.gauge.sub g.gauge).congr ?_,hs.congr ?_,
    (h.joint.sub g.joint).congr ?_,ht.congr ?_⟩
  all_goals intro x; simp only [shift,signedShift,rateShift,signedRateShift]; ring

end ChargeLimit.Fluctuation
