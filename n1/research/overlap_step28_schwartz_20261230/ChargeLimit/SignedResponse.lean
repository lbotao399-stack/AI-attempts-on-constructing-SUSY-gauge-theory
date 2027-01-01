import ChargeLimit.SignedSpin
import ChargeLimit.SignedSchedule

/-! The full weighted response is bounded and measurable even though the unweighted score can be singular. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Signed
open Equation (Mark)
open Model (Smooth averageC)
open Tree (Tangent)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {V : GaugeField N}

lemma scale {O : Equation.Mark N} (h : Tame O) (s : ℂ) :
    Tame (fun U => s • O U) := h.smul measurable_const ⟨‖s‖,fun _ => le_rfl⟩

theorem tame (hc : IsCutoff c) (hb : β ≠ 0) (v w : ℂ) (x : Lattice N) (α : Fin 4) :
    Tame (Equation.weight (wilsonFamily N β hc) (Tree.response β hc v w x α)) := by
  let W := wilsonFamily N β hc
  let S := fun U => Adapter.spin (Adapter.physical U x) (Center.operator U) x α
  have he : Equation.weight W (Tree.response β hc v w x α) =
      fun U => (2*v) • Equation.weight W (Adapter.schedule β hc x α) U +
        (-w) • Equation.weight W S U := by
    funext U
    by_cases hn : W.density U = 0
    · simp [Equation.weight,hn]
    rw [Equation.weight,Tree.response,Adapter.mix hb hc x α (W.regular _ hn),smul_add,
      smul_comm _ (2*v),smul_comm _ (-w)]
    rfl
  rw [he]
  exact (scale (schedule hc hb x α) (2*v)).add
    (scale (admitted_weight (spin x α) W) (-w))

end Signed

end ChargeLimit.Thermal
