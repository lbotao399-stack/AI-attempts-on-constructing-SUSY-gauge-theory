-- SPDX-License-Identifier: Apache-2.0
import OctoberColorMatrix
import OctoberFundedQuadratic

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Lattice YM.RG YM.Precision YM.Stationary YM.Wilson YM.Push.Uniform
open YM.PhysicalNext.Repeat.Legato Filter
open scoped Topology

/-- On every positive lattice side, all diagonal colors measure the same
    complex transverse Wilson mode at each integer mesh momentum. -/
theorem bare_transverse_color {G : Gauge} (hG : G.Simple) (n : Side)
    {μ : ℝ} (positive : 0 < μ) (i j : G.ColorIndex) (l : ℕ) :
    transverseMode (PoleTest (n:=n) firstClip (wil G) μ) i l =
    transverseMode (PoleTest (n:=n) firstClip (wil G) μ) j l := by
  have regular := (startup_determinant_jets (G:=G) (n:=n) firstClip (by rfl) μ positive).right.analyticAt
  have invariant := pole_colored (n:=n) firstClip (wil G) μ
    (initial_bounds G (μ:=1) (C:=1) (Λ:=0) zero_lt_one zero_le_one le_rfl rfl) positive
  apply congrArg (fun z : ℂ => z / (cents n : ℂ))
  exact (finite_two_wave_color_matrix hG regular invariant _ _ i i j).trans (if_pos rfl)

/-- The selected finest-step measurement is exactly independent of its color
    on each finite torus, before taking either limit. -/
theorem funded_transverse_color {G : Gauge} (hG : G.Simple) (R : Run G)
    (s k : ℕ) (i j : G.ColorIndex) :
    fundedTransverseSlope R i s k = fundedTransverseSlope R j s k := by
  unfold fundedTransverseSlope
  simp only [selected_transverse_exact R _ _ _ (inch_pos _)]
  simp_rw [bare_transverse_color hG _ (inch_pos _) i j]

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.bare_transverse_color
#print axioms OctoberRecovery.Stationary.funded_transverse_color
