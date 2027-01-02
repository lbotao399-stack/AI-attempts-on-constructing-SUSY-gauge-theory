import SelectedSector.MovingReadings

/-! Identify the limits at a fixed coupling on exactly the
sequence used by the moving tests. All three equalities use
the same subsequence. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

variable {fam : CouplingFamily} {S : Disk fam} {i : ℕ} {c d : ℕ → ℕ}
    {x H r e : ℝ}

theorem ratio_readback (S : Disk fam) (i N : ℕ) (hx : x ∈ fam.I) :
    ratio ((fam.tr x).size i N) ((fam.tr x).β i N) =
      (S.FP i N x).re / (S.F i N x).re := by
  have h := family_ratio S i N hx
  rwa [S.b_eq _ _ _ hx,Complex.ofReal_re,ratio_congr (size_common fam fam.lo x i N)] at h

theorem PhysicalMontel.actual (D : PhysicalMontel S i c)
    (size : PartitionSize S) (rate : CouplingRate S) (hx : x ∈ Ioo fam.lo fam.hi)
    (ha : 0 < (D.A x).re) (hp : 0 < (D.P x).re) :
    ∃ H r : ℝ, LimitsAt S x i c H r (D.energyAt x) ∧
      Real.exp (-(S.L i ^ 4 * H)) = (D.A x).re := by
  have h := Ioo_subset_Icc_self hx
  have mb := real_in_disk S h
  have a := real_moving D.convA D.holA mb tendsto_const_nhds
  have p := real_moving D.convP D.holP mb tendsto_const_nhds
  have v : 0 < S.L i^4 := pow_pos (side_pos _ _) _
  let H := -Real.log (D.A x).re / S.L i^4
  have eh : Real.exp (-(S.L i^4 * H)) = (D.A x).re := by
    rw [show S.L i^4 * H = -Real.log (D.A x).re by unfold H; field_simp; ring,
      neg_neg,Real.exp_log ha]
  refine ⟨H,(D.P x).re/(D.A x).re,⟨div_pos hp ha,?_,?_,
    D.energy size rate hx ha hp tendsto_const_nhds⟩,eh⟩
  · rw [eh]
    refine a.congr fun j => ?_
    rw [S.F_eq i (c j) x h,Complex.ofReal_re]
  · exact (p.div a ha.ne').congr fun j => (ratio_readback S i (c j) h).symm

theorem PhysicalMontel.realized (D : PhysicalMontel S i (c ∘ d))
    (size : PartitionSize S) (rate : CouplingRate S) (hx : x ∈ Ioo fam.lo fam.hi)
    (hd : StrictMono d) (lim : LimitsAt S x i c H r e) :
    (D.A x).re = Real.exp (-(S.L i ^ 4 * H)) ∧ (D.P x).re = r * (D.A x).re ∧
      D.energyAt x = e := by
  have h := Ioo_subset_Icc_self hx
  have mb := real_in_disk S h
  have a := real_moving D.convA D.holA mb tendsto_const_nhds
  have p := real_moving D.convP D.holP mb tendsto_const_nhds
  have ae : (D.A x).re = Real.exp (-(S.L i ^ 4 * H)) := by
    refine tendsto_nhds_unique a ((lim.vacuum.comp hd.tendsto_atTop).congr fun j => ?_)
    simp only [Function.comp_apply,S.F_eq i _ _ h,Complex.ofReal_re]
  have ha : 0 < (D.A x).re := ae ▸ Real.exp_pos _
  have pe : (D.P x).re = r * (D.A x).re := by
    apply (div_eq_iff ha.ne').mp
    exact tendsto_nhds_unique (p.div a ha.ne')
      ((lim.ratio.comp hd.tendsto_atTop).congr fun j => ratio_readback S i _ h)
  have hp : 0 < (D.P x).re := pe ▸ mul_pos lim.pos ha
  exact ⟨ae,pe,tendsto_nhds_unique
    (D.energy size rate hx ha hp tendsto_const_nhds)
    (lim.energy.comp hd.tendsto_atTop)⟩

#print axioms XuGap.SelectedSector.ratio_readback
#print axioms XuGap.SelectedSector.PhysicalMontel.actual
#print axioms XuGap.SelectedSector.PhysicalMontel.realized
end XuGap.SelectedSector
