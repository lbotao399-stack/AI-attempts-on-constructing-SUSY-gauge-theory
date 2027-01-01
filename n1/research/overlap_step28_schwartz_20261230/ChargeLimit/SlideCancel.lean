import ChargeLimit.SlideColor

/-! Exact cancellation in the Gaussian numerator, including derivatives of the full cutoff at every beta. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Model
open Tree (Tangent)
open Forest (optimum)
open Laplace (point Ambient)
open Haar (Edge)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {D : Tree.Links (N*2)}

variable {v : Space N → ℝ}

lemma twist_cont (N : ℕ+) (r : SU2) : Continuous (twist (N:=N) r) := by
  apply continuous_pi
  intro e
  exact (continuous_const.mul (continuous_apply e)).mul continuous_const

lemma twist_mean (β : ℝ) (c : SU2 → ℝ) (hv : Continuous v) (r : SU2) :
    mean β c (fun F => v (twist r F)) = mean β c v := by
  have h : Continuous (fun F => v F * heat β F) := hv.mul (Laplace.heat_cont β N)
  have he := integral_map (μ:=law (Free N)) (twist_law r N).measurable.aemeasurable h.aestronglyMeasurable
  rw [(twist_law r N).map_eq] at he
  simp only [heat_twist] at he
  rw [Laplace.mean,Laplace.mean,he]

lemma cancelled (β : ℝ) (c : SU2 → ℝ) (hv : Continuous v)
    (h : ∀ F, v (twist 1 F) + v (twist (quarter 0) F) + v (twist (quarter 1) F) +
      v (twist (quarter 2) F) = 0) : mean β c v = 0 := by
  let u := fun r : SU2 => fun F => v (twist r F)
  have hu (r) : Continuous (u r) := hv.comp (twist_cont _ r)
  have h0 : Continuous (fun F => u 1 F + u (quarter 0) F) := (hu 1).add (hu _)
  have h1 : Continuous (fun F => u 1 F + u (quarter 0) F + u (quarter 1) F) :=
    h0.add (hu _)
  have hz : mean β c (fun F => u 1 F + u (quarter 0) F + u (quarter 1) F + u (quarter 2) F) = 0 := by
    have he : (fun F => u 1 F + u (quarter 0) F + u (quarter 1) F + u (quarter 2) F) =
        fun _ => 0 := funext h
    rw [he]
    simp [Laplace.mean]
  rw [Laplace.add _ _ h1 (hu _),Laplace.add _ _ h0 (hu _),Laplace.add _ _ (hu _) (hu _)] at hz
  simp only [u,twist_mean β c hv] at hz
  linarith

theorem cancel_cutoff (k : Tangent P A) (hP : Smooth P) (K : Force.Collar c) (β : ℝ) :
    mean β c (Taylor.first (deform P A (cutoff K))) = 0 :=
  cancelled β c (first_cont hP A (cutoff_smooth K N))
    (four k (cutoff_invariant K N) (cutoff_smooth K N))

theorem cancel_action (k : Tangent P A) (hP : Smooth P) (hc : IsCutoff c) (β : ℝ) :
    mean β c (fun F => prefactor c 1 F * Taylor.first (deform P A energy) F) = 0 := by
  have h : Continuous (fun F => prefactor c 1 F * Taylor.first (deform P A energy) F) :=
    (Laplace.pre_cont hc _).mul (first_cont hP A (energy_smooth N))
  apply cancelled β c h
  intro F
  simp only [weight_twist _ hc,← mul_add]
  rw [four k (energy_invariant N) (energy_smooth N) F,mul_zero]

end Model

end ChargeLimit.Thermal
