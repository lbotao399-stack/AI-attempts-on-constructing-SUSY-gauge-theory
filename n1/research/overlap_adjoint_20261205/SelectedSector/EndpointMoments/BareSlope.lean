import SelectedSector.FiniteReadings
import Recon.Proof.EnergyLimit

/-! Use the original rate bound before imposing any energy
estimate. No model goodness assumption is used in the chain
rule or the positive lower bound on the bare slope. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

open Metric Recon.FamLim
variable {fam : CouplingFamily} (S : Disk fam) (i N : ℕ) {x : ℝ}

theorem family_slope (rate : CouplingRate S) :
    ∃ a > 0, ∀ i N, ∀ x ∈ Ioo fam.lo fam.hi, a ≤ (deriv (S.b i N) x).re := by
  obtain ⟨C,hC⟩ := rate
  obtain ⟨a,ha,B,h⟩ := fam.rate
  refine ⟨a,ha,fun i N x hx => ?_⟩
  have ix := Ioo_subset_Icc_self hx
  have hd := deriv_re (hC i N).1 (real_in_disk S ix)
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Icc_mem_nhds hx.1 hx.2)] with y hne hy
  rw [slope_def_field,S.b_eq i N _ hy,S.b_eq i N _ ix,Complex.ofReal_re,Complex.ofReal_re]
  rcases lt_or_gt_of_ne hne with l|l
  · rw [←neg_div_neg_eq,neg_sub,neg_sub,le_div_iff₀ (sub_pos.mpr l)]
    exact (h i N y hy x ix l.le).1
  · rw [le_div_iff₀ (sub_pos.mpr l)]
    exact (h i N x ix y hy l.le).1

theorem family_ratio (hx : x ∈ fam.I) :
    ratio ((fam.tr fam.lo).size i N) (S.b i N x).re =
      (S.FP i N x).re / (S.F i N x).re := by
  rw [S.F_eq _ _ _ hx,S.FP_eq _ _ _ hx,S.b_eq _ _ _ hx,Complex.ofReal_re,Complex.ofReal_re,
    Complex.ofReal_re,mul_div_mul_left _ _ (Real.exp_pos _).ne',
    ratio_congr (size_common fam fam.lo x i N),(ZA_eq fam x i N).2]
  rfl

def energyValue (V a p da dp b : ℝ) :=
  -(3 / (4 * Real.pi ^ 2)) * (((dp*a-p*da)/a^2*b⁻¹)/(p/a)) / V

theorem family_energy (size : PartitionSize S) (rate : CouplingRate S)
    (hx : x ∈ Ioo fam.lo fam.hi) :
    energy (fam.tr x) i N = energyValue (S.L i^4)
      (S.F i N x).re (S.FP i N x).re (deriv (S.F i N) x).re
      (deriv (S.FP i N) x).re (deriv (S.b i N) x).re := by
  have h := Ioo_subset_Icc_self hx
  have mb := real_in_disk S h
  obtain ⟨a,ha,b⟩ := family_slope S rate
  obtain ⟨C,hC⟩ := rate
  obtain ⟨M,hM⟩ := size
  have b' : HasStrictDerivAt (fun y : ℝ => (S.b i N y).re) (deriv (S.b i N) x).re x :=
    ((((hC i N).1.analyticAt (isOpen_ball.mem_nhds mb)).contDiffAt
      (n := 1)).hasStrictDerivAt le_rfl).real_of_complex
  have nz : (S.F i N x).re ≠ 0 := by
    rw [S.F_eq _ _ _ h,Complex.ofReal_re]
    exact (mul_pos (Real.exp_pos _) (ZA_eq fam x i N).1).ne'
  have d := (deriv_re (hM i N).2.1 mb).div (deriv_re (hM i N).1 mb) nz
  have e := Recon.Family.logDeriv_of_comp (q := ratio ((fam.tr fam.lo).size i N))
    b' (ha.trans_le (b i N x hx)).ne' d
    (by filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using family_ratio S i N hy)
  rw [←model_en (k:=0) (K:=0) (C₁:=0) S h]
  change -(3 / (4 * Real.pi ^ 2)) * logDeriv (ratio ((fam.tr fam.lo).size i N))
    (S.b i N x).re / S.L i^4 = _
  rw [e]
  rfl

#print axioms XuGap.SelectedSector.family_slope
#print axioms XuGap.SelectedSector.family_ratio
#print axioms XuGap.SelectedSector.energyValue
#print axioms XuGap.SelectedSector.family_energy
end XuGap.SelectedSector
