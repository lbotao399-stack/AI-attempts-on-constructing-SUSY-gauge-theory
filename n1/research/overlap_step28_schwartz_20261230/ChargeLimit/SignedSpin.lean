import ChargeLimit.IntegratedRows
import ChargeLimit.CenterSafe

/-! A bounded measurable extension of the spin insertion on the regular coarse set suffices after weighting. -/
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

open Center (Admitted)

lemma coefficient (x : Lattice N) (α s : Fin 4) (a : Fin 3) :
    Tame (fun U => Adapter.contracted (Adapter.physical U x) α s a) := by
  have h : Continuous (fun U => Adapter.contracted (Adapter.physical U x) α s a) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (Model.physical_cont x i j a).mul continuous_const
  exact continuous_tame fun φ => φ.continuous_of_finiteDimensional.comp h

lemma row (p : Component N) : Admitted (fun U => Center.row (Center.operator U) p) :=
  Center.Admitted.sum _ fun q =>
    (Center.of_tame (tame_const (gluino q))).entry (Center.continuous_operator N) p q

lemma spin (x : Lattice N) (α : Fin 4) :
    Admitted (fun U => Adapter.spin (Adapter.physical U x) (Center.operator U) x α) :=
  Center.Admitted.sum _ fun a => Center.Admitted.sum _ fun s =>
    (row (x,s,a)).factor (coefficient x α s a)

lemma admitted_weight {O : Equation.Mark N} (h : Admitted O) (w : Weight N) :
    Tame (Equation.weight w O) := by
  obtain ⟨Y,hy,he⟩ := h
  have heq : Equation.weight w O = Equation.weight w Y := by
    funext U
    by_cases hn : w.density U = 0
    · simp [Equation.weight,hn]
    rw [Equation.weight,Equation.weight,he U (w.regular U hn)]
  rw [heq]
  exact Equation.weight_tame w hy

end Signed

end ChargeLimit.Thermal
