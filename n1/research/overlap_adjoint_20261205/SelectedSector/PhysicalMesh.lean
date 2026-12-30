import SelectedSector.GaugeRead

/-! The common old spacing and the increasing-plateau sea mass
of Common (1) and Start (1). Only the physical period changes the
side at fixed cutoff. The two depth coordinates need not agree. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open ActualFiniteSU2OverlapU01

structure Mesh where
  n₀ : ℕ
  n₀_even : Even n₀
  n₀_min : 2 ≤ n₀
  oldRatio : ℕ
  old_min : 2 ≤ oldRatio
  oldDepth : ℕ
  L : ℕ
  ratio : 2 ≤ L
  N : ℕ
  θ : ℝ
  lower : 0 < θ
  upper : θ < 1

variable (M : Mesh)

def Mesh.steps : ℕ := M.n₀ * M.oldRatio ^ M.oldDepth

def Mesh.spacing : ℝ := (M.steps:ℝ)⁻¹

def Mesh.v : ℕ := ⌈Real.sqrt (⌈(M.N:ℝ)^M.θ⌉₊ : ℝ)⌉₊

def Mesh.rho : ℝ := ((M.L:ℝ)^M.v)⁻¹

theorem Mesh.floor : 2 ≤ M.steps := by
  have h := M.old_min
  exact M.n₀_min.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))

theorem Mesh.physical : 0 < M.spacing ∧ M.spacing ≤ 1 ∧ 0 < M.rho ∧ M.rho ≤ 1 := by
  have hn : 1 ≤ (M.steps:ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) M.floor
  have hL : 1 ≤ (M.L:ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) M.ratio
  exact ⟨by unfold spacing; positivity,inv_le_one_of_one_le₀ hn,
    by unfold rho; positivity,inv_le_one_of_one_le₀ (one_le_pow₀ hL)⟩

def Mesh.geometry (i : ℕ) : Geometry where
  n := M.steps * 3^i
  lower := M.floor.trans (Nat.le_mul_of_pos_right _ (by positivity))
  even := (M.n₀_even.mul_right _).mul_right _

theorem Mesh.side (i : ℕ) : M.spacing * (M.geometry i).n = (3:ℝ)^i := by
  have hn : (M.steps:ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) M.floor)
  change (M.steps:ℝ)⁻¹ * ((M.steps * 3^i:ℕ):ℝ) = _
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,←mul_assoc,inv_mul_cancel₀ hn,one_mul]

def Mesh.stage (i : ℕ) (β : ℝ) (hβ : 0 ≤ β) : ActualU1ResidualStage where
  reference := ⟨M.geometry i,M.spacing,M.physical.1,β,hβ⟩
  rho := M.rho
  rho_nonneg := M.physical.2.2.1.le
  mass_le_one := (mul_le_of_le_one_right M.physical.1.le M.physical.2.2.2).trans M.physical.2.1

#print axioms XuGap.SelectedSector.Mesh
#print axioms XuGap.SelectedSector.Mesh.steps
#print axioms XuGap.SelectedSector.Mesh.spacing
#print axioms XuGap.SelectedSector.Mesh.v
#print axioms XuGap.SelectedSector.Mesh.rho
#print axioms XuGap.SelectedSector.Mesh.floor
#print axioms XuGap.SelectedSector.Mesh.physical
#print axioms XuGap.SelectedSector.Mesh.geometry
#print axioms XuGap.SelectedSector.Mesh.side
#print axioms XuGap.SelectedSector.Mesh.stage
end XuGap.SelectedSector
