import ChargeLimit.SlideCold

/-! The variational and Taylor inputs hold on the actual nonabelian fiber for every twice differentiable coarse path. -/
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

def phase (hP : Smooth P) (k : Tangent P A) : Phase N where
  l := Taylor.first (deform P A energy)
  b := fun t F => Taylor.rem (deform P A energy) t F - Tree.effective A / 16
  linear := first_cont hP A (energy_smooth N)
  second := (rem_cont hP A (energy_smooth N)).sub (Joint.const continuous_const)
  vanish := (cold hP k).1
  flat := sub_eq_zero.mpr (cold hP k).2
  minimum := by
    intro η hη
    filter_upwards [min_rate k hη] with t ht F
    have he := ht F
    rw [Taylor.exact_eq (deform P A energy) t F,a_zero k] at he
    linarith only [he]

theorem shift_eq (hP : Smooth P) (k : Tangent P A) (t : ℝ) (F : Space N) :
    action (P t) (shift A t * F) =
      action 1 F + (phase hP k).change t F + Tree.effective A / 16 * t^2 := by
  have he := Taylor.exact_eq (deform P A energy) t F
  rw [a_zero k,deform_eq,energy_value,field] at he
  rw [Laplace.action,he]
  simp only [Phase.change,phase]
  ring

end Model

end ChargeLimit.Thermal
