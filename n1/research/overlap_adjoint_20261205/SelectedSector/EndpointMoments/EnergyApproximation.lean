import SelectedSector.MeanPrecision
import SelectedSector.IntervalPrices

/-! Both means come from the same finite order K. The precision
counteracts the full lattice action range before taking the
difference and dividing by the physical volume. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

variable (fam : CouplingFamily) (i N : ℕ) (δ : ℝ)

def insertionOrder :=
  endpointOrder fam i N (meanTolerance_pos ((fam.tr fam.lo).size i N) N)

theorem insertion_cut :
    Real.exp (endpointStep fam i N fam.lo * (((fam.tr fam.lo).size i N:ℝ)^4/4800)) ≤
      (2:ℝ)^insertionOrder fam i N * meanTolerance ((fam.tr fam.lo).size i N) N :=
  Nat.find_spec (cutoff_exists _ _ (meanTolerance_pos _ _))

theorem insertion_error (hδ : δ ∈ fam.I)
    (p : PlaquetteLaw ((fam.tr fam.lo).size i N))
    (hb : 0 < p.realTilt (endpointStep fam i N δ)) :
    |p.truncatedAverage (insertionOrder fam i N) (endpointStep fam i N δ) -
      p.average (endpointStep fam i N δ)| ≤ ((N:ℝ)+2)⁻¹ := by
  obtain ⟨h₀,h₁⟩ := endpoint_interval fam i N hδ
  have h := meanTolerance_bounds ((fam.tr fam.lo).size i N) N
  exact (p.mean_precision h₀ h₁ (meanTolerance_pos _ _).le h.1 hb
    (insertion_cut fam i N)).trans h.2.2

def momentEnergy :=
  3 / (4 * Real.pi ^ 2) *
    ((endpointP fam i N).truncatedAverage (insertionOrder fam i N) (endpointStep fam i N δ) -
     (endpointA fam i N).truncatedAverage (insertionOrder fam i N) (endpointStep fam i N δ)) /
        (fam.tr fam.lo).side i ^ 4

theorem momentEnergy_error (hδ : δ ∈ fam.I) :
    |momentEnergy fam i N δ - energy (fam.tr δ) i N| ≤
      3 / (4 * Real.pi ^ 2) * (2*((N:ℝ)+2)⁻¹) / (fam.tr fam.lo).side i ^ 4 := by
  obtain ⟨ha,hp⟩ := endpoint_positive fam i N δ
  have a := abs_le.mp (insertion_error fam i N δ hδ _ ha)
  have p := abs_le.mp (insertion_error fam i N δ hδ _ hp)
  have hr : 0 ≤ 3 / (4 * Real.pi ^ 2) := by positivity
  rw [momentEnergy,endpoint_energy,←sub_div,←mul_sub,abs_div,abs_mul,
    abs_of_nonneg hr,abs_of_nonneg (by positivity : 0 ≤ (fam.tr fam.lo).side i ^ 4)]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hr) (by positivity)
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,p.1,p.2]

theorem inverse_depth : Tendsto (fun N : ℕ => ((N:ℝ)+2)⁻¹) atTop (𝓝 0) :=
  (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
    tendsto_natCast_atTop_atTop).inv_tendsto_atTop

theorem momentEnergy_limit (hδ : δ ∈ fam.I) :
    Tendsto (fun N => momentEnergy fam i N δ - energy (fam.tr δ) i N) atTop (𝓝 0) := by
  have ht := ((inverse_depth.const_mul 2).const_mul
    (3 / (4 * Real.pi ^ 2))).div_const ((fam.tr fam.lo).side i ^ 4)
  simp only [mul_zero,zero_div] at ht
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun N => momentEnergy_error fam i N δ hδ) ht

#print axioms XuGap.SelectedSector.insertionOrder
#print axioms XuGap.SelectedSector.insertion_cut
#print axioms XuGap.SelectedSector.insertion_error
#print axioms XuGap.SelectedSector.momentEnergy
#print axioms XuGap.SelectedSector.momentEnergy_error
#print axioms XuGap.SelectedSector.inverse_depth
#print axioms XuGap.SelectedSector.momentEnergy_limit
end XuGap.SelectedSector
