import ChargeLimit.IntegratedRows

/-! The undivided Ward numerator is tame on the whole fine lattice, without any restriction to a regular stratum. -/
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

open Model (forceMark incident)

lemma force_cont (K : Force.Collar c) (hb : β ≠ 0) (r : Bool) (e : Haar.Edge N) (a : Fin 3) :
    Continuous (fun U => wilsonWeight β c U * Tree.responseLink K β r e a U) := by
  have h : Continuous (forceMark r e a K β) :=
    (Model.bulk_smooth r e a K).continuous.add
      (continuous_const.mul (Model.edge_smooth r e a K).continuous)
  have ha : Continuous (fun U : GaugeField (N*2) => Force.action U) :=
    by simpa only [Function.comp_def,Model.energy_value] using
      (Model.energy_smooth N).continuous.comp (Laplace.point_cont (Haar.Edge (N*2)))
  simp only [Model.force_weight r e a K hb]
  exact continuous_const.mul ((h.comp (Laplace.point_cont _)).mul
    (continuous_const.mul ha).rexp)

lemma ward_cont (hc : IsCutoff c) (hb : β ≠ 0) (x : Lattice N) (i : Fin 4) (a : Fin 3) :
    Continuous (fun U => wilsonWeight β c U *
      Adapter.ward β (wilsonFamily N β hc) x i a U) := by
  obtain ⟨K⟩ := Force.collar hc
  simp only [Model.incident_sum K,mul_left_comm (wilsonWeight _ _ _) (1/2),
    mul_add (wilsonWeight _ _ _)]
  exact continuous_const.mul ((force_cont K hb false (Equation.coarse false x i) a).add
    (force_cont K hb true (Equation.coarse true x i) a))

theorem schedule (hc : IsCutoff c) (hb : β ≠ 0) (x : Lattice N) (α : Fin 4) :
    Tame (Equation.weight (wilsonFamily N β hc) (Adapter.schedule β hc x α)) := by
  apply continuous_tame
  intro φ
  simp only [Equation.weight,Adapter.match_row,Adapter.row,map_smul,map_sum,
    smul_eq_mul,Finset.mul_sum,← mul_assoc,← Complex.ofReal_mul]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ =>
    (Complex.continuous_ofReal.comp (ward_cont hc hb x i a)).mul continuous_const

end Signed

end ChargeLimit.Thermal
