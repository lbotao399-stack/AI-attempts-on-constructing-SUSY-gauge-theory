import SelectedSector.EndpointDisk

/-! The price is tested only on the finite lists. The loss of
two units is absorbed using the physical volume. The converse
works for any such lists. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

open Metric
variable {fam : CouplingFamily} {S : Disk fam} {W : ℕ → ℕ → ℂ → ℂ}

def nodePrices (d : ∀ i N, DiskList S W i N) : Prop :=
  ∃ M : ℝ, ∀ i N, ∀ y ∈ (d i N).points,
    ‖diskFactor S W i N y * (endpointA fam i N).seriesAt (d i N).K (diskStep S i N y)‖ ≤
      Real.exp (M * S.L i ^ 4) ∧
    ‖diskFactor S W i N y * (endpointP fam i N).seriesAt (d i N).K (diskStep S i N y)‖ ≤
      Real.exp (M * S.L i ^ 4)

theorem two_units (M : ℝ) {V : ℝ} (hV : 1 ≤ V) :
    Real.exp (M*V) + 2 ≤ Real.exp ((max M 0 + 2)*V) := by
  have hV' : 0 ≤ V := zero_le_one.trans hV
  have h : Real.exp (M*V) ≤ Real.exp (max M 0 * V) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hV')
  have hp : 1 ≤ Real.exp (max M 0 * V) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (le_max_right _ _) hV')
  have he := Real.add_one_le_exp (2*V)
  have he' : 3 ≤ Real.exp (2*V) := by linarith only [hV,he]
  rw [add_mul,Real.exp_add]
  linarith only [h,hp,mul_le_mul_of_nonneg_left he' (Real.exp_pos (max M 0 * V)).le]

theorem disk_iff_nodes (f : Formulas S W) (volume : ∀ i, 1 ≤ S.L i ^ 4)
    (d : ∀ i N, DiskList S W i N) :
    PartitionBound S ↔ nodePrices d := by
  have ha (i N : ℕ) : (endpointA fam i N).moment 0 ≤ diskMass fam i N :=
    (endpoint_A_zero fam i N).trans_le (le_max_left _ _)
  have hp (i N : ℕ) : (endpointP fam i N).moment 0 ≤ diskMass fam i N :=
    (endpoint_P_zero fam i N).trans_le (le_max_right _ _)
  constructor
  · rintro ⟨M,hM⟩
    refine ⟨max M 0 + 2,fun i N y hy => ?_⟩
    have h' : Real.exp (M*S.L i^4)+1 ≤ Real.exp ((max M 0 + 2)*S.L i^4) :=
      (add_le_add le_rfl (by norm_num : (1:ℝ) ≤ 2)).trans (two_units M (volume i))
    have a := (d i N).backward _ (ha i N) (fun z hz =>
      (formula_moments f i N z).1 ▸ (hM i N z hz).1) y hy
    have p := (d i N).backward _ (hp i N) (fun z hz =>
      (formula_moments f i N z).2 ▸ (hM i N z hz).2) y hy
    exact ⟨a.trans h',p.trans h'⟩
  · rintro ⟨M,hM⟩
    refine ⟨max M 0 + 2,fun i N z hz => ?_⟩
    rw [(formula_moments f i N z).1,(formula_moments f i N z).2]
    exact ⟨((d i N).forward _ (ha i N) (fun y hy => (hM i N y hy).1) z hz).trans
      (two_units M (volume i)),((d i N).forward _ (hp i N)
        (fun y hy => (hM i N y hy).2) z hz).trans (two_units M (volume i))⟩

theorem finiteFactor_of_real_bound (rate : CouplingRate S)
    (realBound : ∀ i N, ∃ B : ℝ, ∀ z ∈ ball (0:ℂ) S.R, -B ≤ (W i N z).re) :
    finiteFactor S W := by
  obtain ⟨T,hT⟩ := diskStep_bound S rate
  intro i N
  obtain ⟨B,hB⟩ := realBound i N
  let r := 6*((fam.tr fam.lo).size i N:ℂ)^4
  refine ⟨Real.exp B * Real.exp (T*‖r‖),fun z hz => ?_⟩
  rw [diskFactor,norm_mul]
  apply mul_le_mul _ _ (norm_nonneg _) (Real.exp_pos _).le
  · rw [Complex.norm_exp,Complex.neg_re,Real.exp_le_exp]
    linarith only [hB z hz]
  · refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul,norm_neg]
    exact mul_le_mul_of_nonneg_right (hT i N z hz) (norm_nonneg _)

#print axioms XuGap.SelectedSector.nodePrices
#print axioms XuGap.SelectedSector.two_units
#print axioms XuGap.SelectedSector.disk_iff_nodes
#print axioms XuGap.SelectedSector.finiteFactor_of_real_bound
end XuGap.SelectedSector
