import SelectedSector.EndpointFloor
import SelectedSector.EnergyApproximation

/-! A common finite moment list at each lattice also gives the
two compensated vacuum readings. The pointwise error is uniform
in the real interval at every fixed physical period. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

variable {fam : CouplingFamily} (S : Disk fam) (i N : ℕ) (x : ℝ)

def momentA :=
  magneticFactor S i N x * (endpointA fam i N).truncated 0
    (insertionOrder fam i N) (endpointStep fam i N x)

def momentP :=
  magneticFactor S i N x * (endpointP fam i N).truncated 0
    (insertionOrder fam i N) (endpointStep fam i N x)

theorem vacuum_error {M : ℝ} (hx : x ∈ fam.I)
    (p : PlaquetteLaw ((fam.tr fam.lo).size i N))
    (bound : magneticFactor S i N x * p.realTilt (endpointStep fam i N x) ≤ M) :
    |magneticFactor S i N x * p.truncated 0 (insertionOrder fam i N) (endpointStep fam i N x) -
      magneticFactor S i N x * p.realTilt (endpointStep fam i N x)| ≤ ((N:ℝ)+2)⁻¹ * M := by
  obtain ⟨lo,hi⟩ := endpoint_interval fam i N hx
  have h := p.partial_relative 0 _ lo hi (insertion_cut fam i N)
  have u := (p.partial_interval 0 (insertionOrder fam i N) lo).1
  rw [p.reading_zero] at h u
  have hp := (magneticFactor_pos S i N x).le
  have ht := (meanTolerance_bounds ((fam.tr fam.lo).size i N) N).2.1
  have hb := mul_le_mul ht bound
    (mul_nonneg hp (p.nonnegative_tilt _)) (by positivity)
  rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_left u hp))]
  linarith only [hb,mul_le_mul_of_nonneg_left h hp]

theorem real_vacua (hx : x ∈ fam.I) :
    (S.F i N x).re = magneticFactor S i N x *
      (endpointA fam i N).realTilt (endpointStep fam i N x) ∧
    (S.FP i N x).re = magneticFactor S i N x *
      (endpointP fam i N).realTilt (endpointStep fam i N x) := by
  rw [S.F_eq _ _ _ hx,S.FP_eq _ _ _ hx,Complex.ofReal_re,Complex.ofReal_re,
    endpoint_A,endpoint_P,magneticFactor,mul_assoc,mul_assoc]
  exact ⟨rfl,rfl⟩

theorem vacuum_precision (size : PartitionBound S) (i : ℕ) :
    ∃ B : ℝ, ∀ N, ∀ x ∈ fam.I,
      |momentA S i N x - (S.F i N x).re| ≤ ((N:ℝ)+2)⁻¹ * B ∧
      |momentP S i N x - (S.FP i N x).re| ≤ ((N:ℝ)+2)⁻¹ * B := by
  obtain ⟨M,b⟩ := size
  refine ⟨Real.exp (M*S.L i^4),fun N x hx => ?_⟩
  obtain ⟨a,p⟩ := b i N _ (real_in_disk S hx)
  obtain ⟨ra,rp⟩ := real_vacua S i N x hx
  rw [ra,rp]
  exact ⟨vacuum_error S i N x hx _ (ra.symm.trans_le ((Complex.re_le_norm _).trans a)),
    vacuum_error S i N x hx _ (rp.symm.trans_le ((Complex.re_le_norm _).trans p))⟩

theorem finite_vacua_limit (size : PartitionBound S) {c : ℕ → ℕ} (hc : StrictMono c)
    {x : ℕ → ℝ} (hx : ∀ j, x j ∈ fam.I) :
    Tendsto (fun j => momentA S i (c j) (x j) - (S.F i (c j) (x j)).re) atTop (𝓝 0) ∧
    Tendsto (fun j => momentP S i (c j) (x j) - (S.FP i (c j) (x j)).re) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := vacuum_precision S size i
  have h := (inverse_depth.comp hc.tendsto_atTop).mul_const B
  rw [zero_mul] at h
  constructor <;> rw [tendsto_zero_iff_abs_tendsto_zero]
  · exact squeeze_zero (fun _ => abs_nonneg _) (fun j => (hB _ _ (hx j)).1) h
  · exact squeeze_zero (fun _ => abs_nonneg _) (fun j => (hB _ _ (hx j)).2) h

theorem finite_energy_limit {c : ℕ → ℕ} (hc : StrictMono c)
    {x : ℕ → ℝ} (hx : ∀ j, x j ∈ fam.I) :
    Tendsto (fun j => momentEnergy fam i (c j) (x j) -
      energy (fam.tr (x j)) i (c j)) atTop (𝓝 0) := by
  have h := (((inverse_depth.comp hc.tendsto_atTop).const_mul 2).const_mul
    (3 / (4 * Real.pi ^ 2))).div_const ((fam.tr fam.lo).side i ^ 4)
  simp only [mul_zero,zero_div] at h
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun j => momentEnergy_error fam i _ _ (hx j)) h

#print axioms XuGap.SelectedSector.momentA
#print axioms XuGap.SelectedSector.momentP
#print axioms XuGap.SelectedSector.vacuum_error
#print axioms XuGap.SelectedSector.real_vacua
#print axioms XuGap.SelectedSector.vacuum_precision
#print axioms XuGap.SelectedSector.finite_vacua_limit
#print axioms XuGap.SelectedSector.finite_energy_limit
end XuGap.SelectedSector
