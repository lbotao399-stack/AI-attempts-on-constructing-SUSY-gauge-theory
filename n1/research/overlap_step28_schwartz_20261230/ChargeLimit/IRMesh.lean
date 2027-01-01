import ChargeLimit.IRAdmissible

/-! The physical radial variable, angular direction and relative external scale. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

open Matrix
open Dispersion (Spin Momentum Phase phase defect sine mass energy)
open Screening (offset spin prod)
variable {i j : Fin 4} {r s t : ℝ} {u v : Space}
open Annulus (axis index)
open Screening (mesh mesh_pos)
open Propagator (momentum)
variable {N : ℕ+} {k : Lattice N}

def rad (k : Lattice N) := mesh N * ‖index k‖
def ratio (k : Lattice N) := ‖index k‖⁻¹
def omega (k : Lattice N) := ratio k • index k

lemma size_pos (k : Lattice N) : 0 < ‖index k‖ := zero_lt_one.trans_le (Annulus.range k).1

lemma rad_pos (k : Lattice N) : 0 < rad k := mul_pos (mesh_pos _) (size_pos _)
lemma ratio_pos (k : Lattice N) : 0 < ratio k := inv_pos.mpr (size_pos _)
lemma ratio_le (k : Lattice N) : ratio k ≤ 1 := inv_le_one_of_one_le₀ (Annulus.range k).1

lemma omega_unit (k : Lattice N) : ‖omega k‖ = 1 := by
  rw [omega,norm_smul,Real.norm_eq_abs,abs_of_pos (ratio_pos k),ratio,inv_mul_cancel₀ (size_pos k).ne']

lemma multiply (k : Lattice N) : rad k * ratio k = mesh N := by
  rw [rad,ratio,mul_assoc,mul_inv_cancel₀ (size_pos k).ne',mul_one]

lemma placement (k : Lattice N) : rad k • (omega k).ofLp = momentum k := by
  rw [omega,show (ratio k • index k).ofLp = ratio k • (index k).ofLp from rfl,
    smul_smul,multiply,Annulus.physical]

lemma radius_le (k : Lattice N) : rad k ≤ 2 * Real.pi := by
  have hn : (0:ℝ) < N.val := by exact_mod_cast N.pos
  exact (mul_le_mul_of_nonneg_left (Annulus.range k).2 (mesh_pos N).le).trans_eq
    (by rw [mesh,div_mul_cancel₀ _ hn.ne'])

lemma step_le (n : 4 ≤ N.val) : mesh N ≤ Real.pi/2 := by
  have hn : (4:ℝ) ≤ N.val := by exact_mod_cast n
  rw [mesh,div_le_iff₀ (by linarith : 0 < (N.val:ℝ))]
  nlinarith [Real.pi_pos]

end ChargeLimit.Infrared
