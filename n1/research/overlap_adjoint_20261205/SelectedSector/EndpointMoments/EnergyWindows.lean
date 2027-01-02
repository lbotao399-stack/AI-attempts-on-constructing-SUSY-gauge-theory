import SelectedSector.TestWindow

/-! Two exact equivalences on the physical interval. The constants
in growth must be chosen before the period, the deficit ceiling
and the grid resolution. The period threshold for the sign must
be chosen before the grid resolution. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

variable {fam : CouplingFamily} (S : Disk fam)

def growthTests : Prop :=
  ∀ η > (0:ℝ), ∃ C > (0:ℝ), ∀ i K,
    windowTests S i K {e | |e| ≤ C * Real.exp (η*K)}

def signTests : Prop :=
  ∀ K : ℝ, ∀ ε > (0:ℝ), ∀ᶠ i in atTop, windowTests S i K {e | -e ≤ ε}

theorem energy_growth_iff (size : PartitionSize S) (rate : CouplingRate S) :
    EnergyGrowth S ↔ growthTests S := by
  constructor
  · intro growth η hη
    obtain ⟨C,h⟩ := growth η hη
    let B := max C 0 + 1
    have hp : 0 < B := add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos
    have lt : C < B := lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right _ one_pos)
    refine ⟨B,hp,fun i K => ?_⟩
    have test := window_of_limits (i:=i) (K:=K) size rate
      (isOpen_lt continuous_id.abs (continuous_const (y := B*Real.exp (η*K)))) (by
      intro x hx c hc H r e lim le
      exact ((h i x hx c hc H r e lim).trans_lt
        (mul_lt_mul_of_pos_right lt (Real.exp_pos _))).trans_le
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left le hη.le)) hp.le))
    intro q
    exact (test q).mono fun N hN x hx s a p => (show |momentEnergy fam i N x| < B * Real.exp (η * K) from hN x hx s a p).le
  · intro tests η hη
    obtain ⟨C,_,h⟩ := tests η hη
    refine ⟨C * Real.exp η,fun i x hx c hc H r e lim => ?_⟩
    have b : |e| ≤ C * Real.exp (η*(H+1)) := window_at_limit
      (U:={e : ℝ | |e| ≤ C * Real.exp (η*(H+1))}) size rate hx hc lim
      (lt_add_of_pos_right H one_pos) (isClosed_le continuous_id.abs continuous_const) (h i (H+1))
    rwa [mul_add,mul_one,Real.exp_add,mul_comm _ (Real.exp η),←mul_assoc] at b

theorem energy_sign_iff (size : PartitionSize S) (rate : CouplingRate S) :
    EnergyNonneg S ↔ signTests S := by
  constructor
  · intro sign K ε he
    filter_upwards [sign K (ε/2) (half_pos he)] with i h
    have test := window_of_limits (i:=i) (K:=K) size rate
      (isOpen_lt continuous_id.neg (continuous_const (y:=ε))) (by
      intro x hx c hc H r e lim le
      exact (h x hx c hc H r e lim le).trans_lt (half_lt_self he))
    intro q
    exact (test q).mono fun N hN x hx s a p => (show -momentEnergy fam i N x < ε from hN x hx s a p).le
  · intro tests K ε he
    filter_upwards [tests (K+1) ε he] with i test x hx c hc H r e lim h
    exact window_at_limit (U:={e : ℝ | -e ≤ ε}) size rate hx hc lim (h.trans_lt (lt_add_of_pos_right _ one_pos))
      (isClosed_le continuous_id.neg continuous_const) test

#print axioms XuGap.SelectedSector.growthTests
#print axioms XuGap.SelectedSector.signTests
#print axioms XuGap.SelectedSector.energy_growth_iff
#print axioms XuGap.SelectedSector.energy_sign_iff
end XuGap.SelectedSector
