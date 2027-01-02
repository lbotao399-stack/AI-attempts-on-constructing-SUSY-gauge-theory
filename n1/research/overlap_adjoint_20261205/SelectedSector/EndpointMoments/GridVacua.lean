import SelectedSector.FiniteReadings
import SelectedSector.SamplingGrid
import SelectedSector.TwistDense

/-! Compare the truncated grid values with the actual compensated
values, including points near either endpoint of the interval. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

variable {fam : CouplingFamily} {S : Disk fam} {ε x : ℝ}

theorem partition_weaken (size : PartitionSize S) : PartitionBound S := by
  obtain ⟨M,hM⟩ := size
  exact ⟨M,fun i N => (hM i N).2.2⟩

theorem node_precision (size : PartitionSize S) (i : ℕ) (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ y ∈ realNodes fam N,
      |momentA S i N y - (S.F i N y).re| ≤ ε ∧
      |momentP S i N y - (S.FP i N y).re| ≤ ε := by
  obtain ⟨B,hB⟩ := vacuum_precision S (partition_weaken size) i
  have h := inverse_depth.mul_const B
  rw [zero_mul] at h
  filter_upwards [h.eventually (ge_mem_nhds he)] with N v y hy
  obtain ⟨a,p⟩ := hB N y (nodes_inside fam N hy)
  exact ⟨a.trans v,p.trans v⟩

theorem sampled_precision (size : PartitionSize S) (i : ℕ) (hx : x ∈ fam.I)
    (he : 0 < ε) :
    ∀ᶠ N in atTop,
      |momentA S i N (sampled fam N x) - (S.F i N x).re| ≤ ε ∧
      |momentP S i N (sampled fam N x) - (S.FP i N x).re| ≤ ε := by
  have near := (sampled_limit fam x hx).eventually (flux_uniform_near size i hx (half_pos he))
  filter_upwards [near,node_precision size i (half_pos he)] with N move h
  obtain ⟨a,p⟩ := h _ (sampled_mem fam N x hx)
  have ha := (Complex.abs_re_le_norm _).trans (move N).2.le
  have hp := (Complex.abs_re_le_norm _).trans (move N).1.le
  rw [Complex.sub_re] at ha hp
  constructor
  · exact (abs_sub_le _ _ _).trans ((add_le_add a ha).trans_eq (add_halves ε))
  · exact (abs_sub_le _ _ _).trans ((add_le_add p hp).trans_eq (add_halves ε))

def meshTwist (S : Disk fam) : Prop :=
  ∀ i, ∀ ε > (0:ℝ), ∀ᶠ N in atTop, ∀ y ∈ realNodes fam N,
    momentP S i N y ≤ momentA S i N y + ε

theorem mesh_twist_iff (size : PartitionSize S) : TwistBound S ↔ meshTwist S := by
  constructor
  · intro twist i ε he
    have h : ∀ y ∈ fam.I, ∀ r > 0, ∀ᶠ N in atTop, (S.FP i N y).re ≤ (S.F i N y).re + r := by
      intro y hy r hr
      filter_upwards [twist i y hy r hr] with N hN
      rwa [S.FP_eq _ _ _ hy,S.F_eq _ _ _ hy,Complex.ofReal_re,Complex.ofReal_re]
    have pos : 0 < ε/3 := by positivity
    filter_upwards [twist_dense size subset_closure h pos,node_precision size i pos]
      with N hn bound y hy
    obtain ⟨a,p⟩ := bound y hy
    linarith only [hn y (nodes_inside fam N hy),(abs_le.mp a).1,(abs_le.mp p).2]
  · intro t i x hx ε he
    have pos : 0 < ε/3 := by positivity
    filter_upwards [t i _ pos,sampled_precision size i hx pos] with N h ⟨a,p⟩
    rw [S.F_eq i N x hx,Complex.ofReal_re] at a
    rw [S.FP_eq i N x hx,Complex.ofReal_re] at p
    linarith only [h _ (sampled_mem fam N x hx),(abs_le.mp a).2,(abs_le.mp p).1]

def meshFloor (S : Disk fam) (k : ℕ) : Prop :=
  ∀ i < k, ∃ b > 0, ∀ᶠ N in atTop, ∀ y ∈ realNodes fam N, b ≤ momentP S i N y

theorem mesh_floor_iff (size : PartitionSize S) (k : ℕ) : SmallBoxes S k ↔ meshFloor S k := by
  constructor
  · rintro ⟨A,h⟩ i hi
    refine ⟨_,half_pos (Real.exp_pos (-A)),?_⟩
    filter_upwards [node_precision size i (half_pos (Real.exp_pos (-A)))] with N pr y hy
    have hx := nodes_inside fam N hy
    have b := (pr y hy).2
    rw [S.FP_eq i N y hx,Complex.ofReal_re] at b
    linarith only [h i hi N y hx,(abs_le.mp b).1]
  · intro tests
    apply (small_boxes_iff_pointwise size).mpr
    intro i hi x hx
    obtain ⟨b,hb,h⟩ := tests i hi
    refine ⟨_,half_pos hb,?_⟩
    filter_upwards [h,sampled_precision size i hx (half_pos hb)] with N pr hp
    have a := hp.2
    rw [S.FP_eq i N x hx,Complex.ofReal_re] at a
    linarith only [pr _ (sampled_mem fam N x hx),(abs_le.mp a).2]

#print axioms XuGap.SelectedSector.partition_weaken
#print axioms XuGap.SelectedSector.node_precision
#print axioms XuGap.SelectedSector.sampled_precision
#print axioms XuGap.SelectedSector.meshTwist
#print axioms XuGap.SelectedSector.mesh_twist_iff
#print axioms XuGap.SelectedSector.meshFloor
#print axioms XuGap.SelectedSector.mesh_floor_iff
end XuGap.SelectedSector
