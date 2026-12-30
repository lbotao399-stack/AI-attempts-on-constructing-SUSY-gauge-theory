import SelectedSector.StationaryRead
import SelectedSector.FitResponse

/-! Use the same signed gauge and thermal readings on each prefix,
including exactly the first K levels of the longer history. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualU03FixedTrajectory948 ActualU03TrajectoryPacket948 ActualU03Ray948

open ActualU03UniformFit948 ActualU03HolomorphicFit948 ActualU03FitBounds948
open ActualU03TrajectoryResponse948 Metric Asymptotics
variable {n : ℕ} {x δ κ Cg Cf E : ℝ}

theorem Tuning.solved_eq (T : Tuning n x δ κ) : solved T.packet δ = T.beta := by
  have hδ : ‖(δ:ℂ)‖ ≤ T.packet.r 0/8 := by simpa using T.displacement.le
  exact T.unique.unique (solved_spec T.packet δ hδ) T.fit

theorem Tuning.reading (T : Tuning n x δ κ) :
    (fitReading T.packet (Fin.last n) κ δ).re = T.bare := by
  simp [fitReading,T.solved_eq,Tuning.bare]

variable {M : Mesh} {i : ℕ} {T : Tuning M.oldDepth x δ κ}

theorem StationaryRead.prefix (R : StationaryRead M i T Cg Cf E)
    (K : ℕ) (hk : K ≤ M.oldDepth) :
    |(∑ j ∈ Finset.range K, (T.packet.m j).re) +
      3 / Real.pi^2 * (K * Real.log M.oldRatio)| ≤ 2*Cg + 2*Cf + 8*E := by
  have hL : 2 ≤ (M.oldRatio:ℝ) := by exact_mod_cast M.old_min
  have hg := gauge_sum K (by linarith : 0 < (M.oldRatio:ℝ))
    R.ug R.H (fun j hj => R.gauge j (hj.trans hk))
    (fun j hj => R.restricted j (hj.trans_le hk))
  have hf := thermal_sum K hL (M.terminal_ge i) R.error_nonneg R.uf R.J
    (fun j hj => R.thermal j (hj.trans hk)) (fun j hj => R.comparison j (hj.trans_le hk))
  rw [Finset.sum_congr rfl (fun j hj => R.actual j ((Finset.mem_range.mp hj).trans_le hk)),
      Finset.sum_add_distrib,abs_le]
  have he : 3 / Real.pi^2 * (K * Real.log M.oldRatio) =
      K * (11 * Real.log M.oldRatio / (3 * Real.pi^2)) -
      K * (2 * Real.log M.oldRatio / (3 * Real.pi^2)) := by ring
  rw [he]
  rw [abs_le] at hg hf
  constructor <;> linarith only [hg,hf]

#print axioms XuGap.SelectedSector.Tuning.solved_eq
#print axioms XuGap.SelectedSector.Tuning.reading
#print axioms XuGap.SelectedSector.StationaryRead.prefix
end XuGap.SelectedSector
