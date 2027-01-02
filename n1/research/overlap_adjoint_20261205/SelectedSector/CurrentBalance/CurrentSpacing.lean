import SelectedSector.CurrentRead
import LatticeDag.Split.Lattice

/-! A pulse fitting in a side of length 3^i. Its scale grows at least geometrically every five periods. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

open GoT LatticeGap.Xi LatticeDag.BoundsSplit
variable {fam : CouplingFamily} {S : Disk fam} {x H r e : ℝ} {i N : ℕ} {c : ℕ → ℕ}

def currentScale (i : ℕ) := (3:ℝ)^((i-2)/5)

theorem scale_fits {j l : ℕ} (mesh : Lattices fam j l) (x : ℝ) (hi : 7 ≤ i) :
    2 ≤ currentScale i ∧ 4*(currentScale i)^5 ≤ (fam.tr x).side i := by
  rw [fam.side_common x fam.lo,mesh.side]
  unfold currentScale
  have p : 1 ≤ (i-2)/5 := by omega
  have h : 2+(i-2)/5*5 ≤ i := by omega
  constructor
  · exact (show (2:ℝ) ≤ 3^1 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) p)
  · rw [←pow_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ 3^2 by norm_num)
      (by positivity)) ?_
    rw [←pow_add]
    exact pow_le_pow_right₀ (by norm_num) h

theorem scale_large : Tendsto currentScale atTop atTop := by
  have t : Tendsto (fun i : ℕ => (i-2)/5) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (2+5*n)] with i hi
    omega
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3)).comp t

theorem limits_thin (lim : LimitsAt S x i c H r e) {b : ℕ → ℕ} (mono : StrictMono b) :
    LimitsAt S x i (c ∘ b) H r e where
  pos := lim.pos
  vacuum := lim.vacuum.comp mono.tendsto_atTop
  ratio := lim.ratio.comp mono.tendsto_atTop
  energy := lim.energy.comp mono.tendsto_atTop

#print axioms XuGap.SelectedSector.currentScale
#print axioms XuGap.SelectedSector.scale_fits
#print axioms XuGap.SelectedSector.scale_large
#print axioms XuGap.SelectedSector.limits_thin
end XuGap.SelectedSector
