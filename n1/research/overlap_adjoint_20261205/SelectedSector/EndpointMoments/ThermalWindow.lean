import SelectedSector.CommonLimits

/-! A compact real subinterval, a ceiling for the deficit and a
positive lower threshold for the compensated magnetic integral
suffice. There is no additional cutoff on the finite energies. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

variable {fam : CouplingFamily} {S : Disk fam} {i : ℕ} {J U : Set ℝ} {K b : ℝ}

theorem thermal_window (size : PartitionSize S) (rate : CouplingRate S)
    (compact : IsCompact J) (inside : J ⊆ Ioo fam.lo fam.hi)
    (hb : 0 < b) (op : IsOpen U)
    (claim : ∀ x ∈ J, ∀ c, StrictMono c → ∀ H r e,
      LimitsAt S x i c H r e → H ≤ K → e ∈ U) :
    ∀ᶠ N in atTop, ∀ x ∈ J, Real.exp (-(S.L i^4*K)) ≤ momentA S i N x →
      b ≤ momentP S i N x → momentEnergy fam i N x ∈ U := by
  by_contra h
  rw [not_eventually] at h
  push_neg at h
  obtain ⟨c,hc,bad⟩ := extraction_of_frequently_atTop h
  choose y sy la lp out using bad
  obtain ⟨x,hx,d,hd,lim⟩ := compact.isSeqCompact sy
  obtain ⟨f,hf,⟨D⟩⟩ := physical_montel S i (c ∘ d) size rate
  let u := (y ∘ d) ∘ f
  have su : ∀ j, u j ∈ Ioo fam.lo fam.hi := fun j => inside (sy (d (f j)))
  have hu : Tendsto u atTop (𝓝 x) := lim.comp hf.tendsto_atTop
  have mono := (hc.comp hd).comp hf
  obtain ⟨a,p⟩ := D.finite size mono (Ioo_subset_Icc_self (inside hx)) hu
    (fun j => Ioo_subset_Icc_self (su j))
  have ha := ge_of_tendsto' a (fun j => la (d (f j)))
  have hp := hb.trans_le (ge_of_tendsto' p (fun j => lp (d (f j))))
  have pos := (Real.exp_pos _).trans_le ha
  obtain ⟨H,r,l,he⟩ := D.actual size rate (inside hx) pos hp
  rw [←he,Real.exp_le_exp,neg_le_neg_iff] at ha
  have low := le_of_mul_le_mul_left ha (pow_pos (side_pos _ _) 4)
  have energy := D.finite_energy size rate mono (inside hx) pos hp hu (fun j => Ioo_subset_Icc_self (su j))
  obtain ⟨j,hj⟩ := (energy.eventually (op.mem_nhds (claim x hx _ mono H r _ l low))).exists
  exact out (d (f j)) hj

#print axioms XuGap.SelectedSector.thermal_window
end XuGap.SelectedSector
