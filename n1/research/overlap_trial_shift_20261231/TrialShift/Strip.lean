import TrialShift.Floor

/-! Use the existing trajectory and scalar on the left strip of width four times the shift budget. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy FirstPeriod
open scoped ENNReal

namespace TrialShift

variable {F : CouplingFamily} {C : ℝ}

def strip (F : CouplingFamily) (hc : 0 < C) (width : F.lo + 4*C ≤ F.hi) : CouplingFamily where
  lo := F.lo
  hi := F.lo + 4*C
  lt := by linarith
  tr := F.tr
  a_common := F.a_common
  side_common := F.side_common
  rate := by
    obtain ⟨a, ha, b, r⟩ := F.rate
    exact ⟨a, ha, b, fun i N x hx y hy =>
      r i N x ⟨hx.1, hx.2.trans width⟩ y ⟨hy.1,hy.2.trans width⟩⟩

variable (hc : 0 < C) (width : F.lo + 4*C ≤ F.hi)

theorem subset_strip : (strip F hc width).I ⊆ F.I :=
  Icc_subset_Icc le_rfl width

def restrictDisk (S : Disk F) : Disk (strip F hc width) where
  R := S.R
  pos := S.pos
  lo := S.lo
  hi := width.trans S.hi
  w := S.w
  F := S.F
  FP := S.FP
  b := S.b
  F_eq := fun i N x h => S.F_eq i N x (subset_strip hc width h)
  FP_eq := fun i N x h => S.FP_eq i N x (subset_strip hc width h)
  b_eq := fun i N x h => S.b_eq i N x (subset_strip hc width h)

variable {S : Disk F}

theorem point_strip {d : ℕ} (size : PartitionSize S) (floor : PointFloor S d) :
    PointFloor (restrictDisk hc width S) d := by
  obtain ⟨M,h⟩ := size
  obtain ⟨A,a⟩ := floor
  obtain ⟨θ,hθ,B,hB,m⟩ := Recon.analyticMoment S.R S.pos M A
  have sub : (strip F hc width).I ⊆ Icc (-(S.R/8)) (S.R/8) :=
    (subset_strip hc width).trans (Icc_subset_Icc (by linarith [S.lo,S.pos]) S.hi)
  refine ⟨(B.toReal / (F.lo+4*C-F.lo)+1)/θ, fun i => ?_⟩
  filter_upwards [a i] with N u
  obtain ⟨x,hx,hv⟩ := u
  have v : 0 < S.L (i*d)^4 := pow_pos (Energy.side_pos F.lo _) _
  have y := h (i*d) N
  have t := m _ v _ y.2.1 (fun z hz => (y.2.2 z hz).2) ⟨x, abs_le.mpr
    ⟨by linarith [S.pos,S.lo,hx.1], hx.2.trans S.hi⟩, hv⟩
  exact move_point hθ v hB (strip F hc width).lt
    (fun z hz => norm_pos_P (subset_strip hc width hz) _ _) ((lintegral_mono_set sub).trans t)

theorem sign_strip (sign : EnergyNonneg S) : EnergyNonneg (restrictDisk hc width S) := by
  intro k ε p
  filter_upwards [sign k ε p] with i j
  intro x hx c q H r e lim
  exact j x ⟨hx.1,lt_of_lt_of_le hx.2 width⟩ c q H r e
    ⟨lim.pos,lim.vacuum,lim.ratio,lim.energy⟩

end TrialShift

#print axioms TrialShift.subset_strip
#print axioms TrialShift.point_strip
#print axioms TrialShift.sign_strip
