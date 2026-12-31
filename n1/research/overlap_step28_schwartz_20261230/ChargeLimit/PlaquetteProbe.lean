import ChargeLimit.PlaquetteClassification

/-! One and the same compact joint probe detects every nonzero
coefficient even before taking a limit. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}

open Ordered
open scoped SchwartzMap

variable {ι : Type} {s : Bool} {L : Regulators} {out : ι → Paper.Field}
open scoped ComplexOrder
open Tubes

theorem probe_finite (N : ℕ+) {a : ℝ} (ha : 0 < a) :
    0 < Cubes.quadrature N a (Cubes.diagonal Cubes.probe) := by
  have hp : 0 < (a:ℂ)^(4*1) := by exact_mod_cast pow_pos ha _
  have hn (y : Paper.Space) : 0 ≤ Cubes.probe (fun _ => y) := by
    rw [Cubes.probe_value]
    exact_mod_cast sq_nonneg (bump 0 y)
  have hz : position a (0 : Lattice N) = 0 := by
    ext i
    simp [position]
  have ho : Cubes.probe (fun _ => position a (0 : Lattice N)) = 1 := by
    rw [Cubes.probe_value,hz,(bump 0).one_of_mem_closedBall
      (Metric.mem_closedBall_self (bump 0).rIn_pos.le)]
    simp
  have he : 0 < Cubes.probe (fun _ => position a (0 : Lattice N)) :=
    ho.symm ▸ (zero_lt_one : (0:ℂ) < 1)
  exact Finset.sum_pos' (fun x _ => mul_nonneg hp.le (hn (position a (x 0))))
    ⟨(0 : Fin 1 → Lattice N),Finset.mem_univ _,mul_pos hp he⟩

theorem probe_recovers (hc : IsCutoff c) (hw : IndexWindow N c)
    {a : ℝ} (ha : 0 < a) (β : ℝ) {Z : MatrixZ} {i j : ι}
    (hi : Chiral Z (out i) s) (hj : Chiral Z (out j) s) :
    latticeCorrelation (N:=N) a β c Z ![out i,out j] Cubes.probe /
      Cubes.quadrature N a (Cubes.diagonal Cubes.probe) =
        coefficient N a β c Z s out i j := by
  rw [mixed_formula hc hw a β hi hj,mul_div_cancel_right₀ _ (probe_finite N ha).ne']

end ChargeLimit.Plaquette
