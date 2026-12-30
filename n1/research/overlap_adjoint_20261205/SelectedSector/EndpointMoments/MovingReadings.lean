import SelectedSector.PhysicalMontel

/-! Pass simultaneously at stationary and moving real arguments
on the extracted sequence. A positive limiting denominator is
required in each ensemble when reading the energy. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

open Metric
variable {fam : CouplingFamily} {S : Disk fam} {i : ℕ} {c : ℕ → ℕ}
    (D : PhysicalMontel S i c) {x : ℝ} {u : ℕ → ℝ}

theorem PhysicalMontel.finite (size : PartitionSize S) (hc : StrictMono c)
    (hx : x ∈ fam.I) (hu : Tendsto u atTop (𝓝 x)) (su : ∀ j, u j ∈ fam.I) :
    Tendsto (fun j => momentA S i (c j) (u j)) atTop (𝓝 (D.A x).re) ∧
    Tendsto (fun j => momentP S i (c j) (u j)) atTop (𝓝 (D.P x).re) := by
  have a := real_moving D.convA D.holA (real_in_disk S hx) hu
  have p := real_moving D.convP D.holP (real_in_disk S hx) hu
  have b : PartitionBound S := by
    obtain ⟨M,hM⟩ := size
    exact ⟨M,fun i N => (hM i N).2.2⟩
  obtain ⟨e,f⟩ := finite_vacua_limit S i b hc su
  constructor
  · simpa only [sub_add_cancel,zero_add] using e.add a
  · simpa only [sub_add_cancel,zero_add] using f.add p

def PhysicalMontel.energyAt (x : ℝ) :=
  energyValue (S.L i^4) (D.A x).re (D.P x).re
    (deriv D.A x).re (deriv D.P x).re (D.slope x).re

theorem PhysicalMontel.positive_slope (rate : CouplingRate S) (hx : x ∈ Ioo fam.lo fam.hi) :
    0 < (D.slope x).re := by
  obtain ⟨a,ha,h⟩ := family_slope S rate
  exact ha.trans_le (ge_of_tendsto' (real_moving D.convB D.holB
    (real_in_disk S (Ioo_subset_Icc_self hx)) tendsto_const_nhds)
    fun j => h i (c j) x hx)

theorem PhysicalMontel.energy (size : PartitionSize S) (rate : CouplingRate S)
    (hx : x ∈ Ioo fam.lo fam.hi) (ha : 0 < (D.A x).re) (hp : 0 < (D.P x).re)
    (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun j => LatticeDag.Energy.energy (fam.tr (u j)) i (c j)) atTop
      (𝓝 (D.energyAt x)) := by
  have mb := real_in_disk S (Ioo_subset_Icc_self hx)
  have a := real_moving D.convA D.holA mb hu
  have p := real_moving D.convP D.holP mb hu
  have b := real_moving D.convB D.holB mb hu
  have h := D.positive_slope rate hx
  have read := fun j => family_energy S i (c j) size rate (x := u j)
  obtain ⟨M,hM⟩ := size
  have da := real_moving (D.convA.deriv (.of_forall fun j => (hM i _).1) isOpen_ball)
    (D.holA.deriv isOpen_ball) mb hu
  have dp := real_moving (D.convP.deriv (.of_forall fun j => (hM i _).2.1) isOpen_ball)
    (D.holP.deriv isOpen_ball) mb hu
  have t := ((((((dp.mul a).sub (p.mul da)).div (a.pow 2) (pow_ne_zero 2 ha.ne')).mul
    (b.inv₀ h.ne')).div (p.div a ha.ne') (div_ne_zero hp.ne' ha.ne')).const_mul
      (-(3 / (4 * Real.pi ^ 2)))).div_const (S.L i^4)
  refine t.congr' ?_
  filter_upwards [hu.eventually (isOpen_Ioo.mem_nhds hx)] with j hj
  exact (read j hj).symm

theorem PhysicalMontel.finite_energy (size : PartitionSize S) (rate : CouplingRate S)
    (hc : StrictMono c) (hx : x ∈ Ioo fam.lo fam.hi) (ha : 0 < (D.A x).re)
    (hp : 0 < (D.P x).re) (hu : Tendsto u atTop (𝓝 x)) (su : ∀ j, u j ∈ fam.I) :
    Tendsto (fun j => momentEnergy fam i (c j) (u j)) atTop (𝓝 (D.energyAt x)) := by
  have h := finite_energy_limit i hc su
  simpa only [sub_add_cancel,zero_add] using h.add (D.energy size rate hx ha hp hu)

#print axioms XuGap.SelectedSector.PhysicalMontel.finite
#print axioms XuGap.SelectedSector.PhysicalMontel.energyAt
#print axioms XuGap.SelectedSector.PhysicalMontel.positive_slope
#print axioms XuGap.SelectedSector.PhysicalMontel.energy
#print axioms XuGap.SelectedSector.PhysicalMontel.finite_energy
end XuGap.SelectedSector
