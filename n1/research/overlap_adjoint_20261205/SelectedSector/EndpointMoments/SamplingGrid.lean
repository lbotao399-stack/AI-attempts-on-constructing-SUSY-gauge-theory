import SelectedSector.EnergyApproximation

/-! One real mesh for every period and both ensembles. At depth
N the mesh depends on the endpoints alone. Include the left
endpoint and round down in steps of 1/(N+2). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

variable (fam : CouplingFamily) (N : ℕ) (x : ℝ)

def realNodes : Finset ℝ :=
  (Finset.range (⌊(fam.hi - fam.lo)*((N:ℝ)+2)⌋₊+1)).image
    (fun j : ℕ => fam.lo + (j:ℝ)/((N:ℝ)+2))

def sampled :=
  fam.lo + (⌊(x-fam.lo)*((N:ℝ)+2)⌋₊:ℝ) / ((N:ℝ)+2)

theorem nodes_inside {y : ℝ} (hy : y ∈ realNodes fam N) : y ∈ fam.I := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have a := sub_nonneg.mpr fam.lt.le
  have b : (j:ℝ) ≤ (fam.hi - fam.lo)*((N:ℝ)+2) :=
    (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  exact ⟨le_add_of_nonneg_right (by positivity),
    by linarith only [(div_le_iff₀ (by positivity : (0:ℝ)<N+2)).mpr b]⟩

theorem sampled_mem (hx : x ∈ fam.I) : sampled fam N x ∈ realNodes fam N := by
  refine Finset.mem_image.mpr ⟨⌊(x-fam.lo)*((N:ℝ)+2)⌋₊,Finset.mem_range.mpr
    (Nat.lt_succ_of_le ?_),rfl⟩
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (sub_le_sub_right hx.2 _) (by positivity))

theorem sample_precision (hx : x ∈ fam.I) :
    |sampled fam N x - x| ≤ ((N:ℝ)+2)⁻¹ := by
  have hp : 0 < (N:ℝ)+2 := by positivity
  have hn := sub_nonneg.mpr hx.1
  have h := Nat.floor_le (by positivity : 0 ≤ (x-fam.lo)*((N:ℝ)+2))
  have b := Nat.lt_floor_add_one ((x-fam.lo)*((N:ℝ)+2))
  rw [abs_le,sampled,←one_div]
  constructor
  · have low := (lt_div_iff₀ hp).mpr b
    rw [add_div] at low
    linarith only [low]
  · have := (div_le_iff₀ hp).mpr h
    linarith only [this,show 0 ≤ 1/((N:ℝ)+2) by positivity]

theorem sampled_limit (hx : x ∈ fam.I) : Tendsto (fun j => sampled fam j x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun N => by
    rw [Real.dist_eq]
    exact sample_precision fam N x hx) inverse_depth

#print axioms XuGap.SelectedSector.realNodes
#print axioms XuGap.SelectedSector.sampled
#print axioms XuGap.SelectedSector.nodes_inside
#print axioms XuGap.SelectedSector.sampled_mem
#print axioms XuGap.SelectedSector.sample_precision
#print axioms XuGap.SelectedSector.sampled_limit
end XuGap.SelectedSector
