import SelectedSector.GaugeEndpoints
import SelectedSector.OneFieldEndpoints

/-! Original stationary increment, Occupied trajectory §2, Running
§§1–2 and Screening §§3–4. The signed readings must belong to the
same Tuning at that volume and depth. There is no fitted slope input. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {x δ κ : ℝ} (M : Mesh)

def Mesh.xN (x : ℝ) := x + M.oldDepth * (11 * Real.log M.oldRatio / (3 * Real.pi^2))

def Mesh.outerRadius (x : ℝ) := M.xN x / (1 + Real.log (M.xN x))^30

def Mesh.terminal (i : ℕ) : ℝ := M.n₀ * (3:ℝ)^i

def Mesh.sideAt (i j : ℕ) : ℝ := M.terminal i * (M.oldRatio:ℝ)^j

theorem Mesh.terminal_ge (i : ℕ) : 1 ≤ M.terminal i := by
  have h : 1 ≤ (M.n₀:ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) M.n₀_min)
  exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (by norm_num))

structure StationaryRead (M : Mesh) (i : ℕ) (T : Tuning M.oldDepth x δ κ)
    (Cg Cf E : ℝ) where
  ug : ℕ → ℝ
  uf : ℕ → ℝ
  H : ℕ → ℝ → ℝ
  J : ℕ → ℝ
  actual : ∀ j < M.oldDepth, (T.packet.m j).re = ug j + uf j
  gauge : ∀ j ≤ M.oldDepth, ∀ᶠ d in 𝓝[>] (0:ℝ), |H j d| ≤ Cg
  restricted : ∀ j < M.oldDepth,
    Tendsto (fun d => H (j+1) d - H j (M.oldRatio*d)) (𝓝[>] (0:ℝ))
      (𝓝 (ug j + 11 * Real.log M.oldRatio / (3 * Real.pi^2)))
  thermal : ∀ j ≤ M.oldDepth,
    |J j - 2/(3 * Real.pi^2) * Real.log (M.sideAt i j)| ≤ Cf
  comparison : ∀ j < M.oldDepth, |J j + uf j - J (j+1)| ≤
    E * ((1 + Real.log (M.sideAt i j)) / (M.sideAt i j))
  error_nonneg : 0 ≤ E
  radius : T.packet.r M.oldDepth ≤ M.outerRadius x

variable {M : Mesh} {i : ℕ} {T : Tuning M.oldDepth x δ κ} {Cg Cf E : ℝ}

theorem StationaryRead.increment (R : StationaryRead M i T Cg Cf E) :
    |(∑ j ∈ Finset.range M.oldDepth, (T.packet.m j).re) +
      3 / Real.pi^2 * (M.oldDepth * Real.log M.oldRatio)| ≤ 2*Cg + 2*Cf + 8*E := by
  have hL : 2 ≤ (M.oldRatio:ℝ) := by exact_mod_cast M.old_min
  have hg := gauge_sum M.oldDepth (by linarith : 0 < (M.oldRatio:ℝ))
    R.ug R.H R.gauge R.restricted
  have hf := thermal_sum M.oldDepth hL (M.terminal_ge i) R.error_nonneg
    R.uf R.J R.thermal R.comparison
  rw [Finset.sum_congr rfl (fun j hj => R.actual j (Finset.mem_range.mp hj)),Finset.sum_add_distrib]
  have e : 3 / Real.pi^2 * (M.oldDepth * Real.log M.oldRatio) =
      M.oldDepth * (11 * Real.log M.oldRatio / (3 * Real.pi^2)) -
      M.oldDepth * (2 * Real.log M.oldRatio / (3 * Real.pi^2)) := by ring
  rw [e]
  rw [abs_le] at hg hf ⊢
  constructor <;> linarith only [hg,hf]

#print axioms XuGap.SelectedSector.Mesh.xN
#print axioms XuGap.SelectedSector.Mesh.outerRadius
#print axioms XuGap.SelectedSector.Mesh.terminal
#print axioms XuGap.SelectedSector.Mesh.sideAt
#print axioms XuGap.SelectedSector.Mesh.terminal_ge
#print axioms XuGap.SelectedSector.StationaryRead
#print axioms XuGap.SelectedSector.StationaryRead.increment
end XuGap.SelectedSector
