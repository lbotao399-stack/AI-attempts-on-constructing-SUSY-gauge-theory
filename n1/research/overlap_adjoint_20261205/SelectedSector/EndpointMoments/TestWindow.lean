import SelectedSector.SamplingGrid
import SelectedSector.ThermalWindow

/-! At resolution q, exclude only endpoints and magnetic values
within 1/(q+2) of zero. The test sites in the coupling interval
are specified independently of all measured moments. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

variable {fam : CouplingFamily} {S : Disk fam} {i : ℕ} {K : ℝ} {U : Set ℝ}

def testInterval (fam : CouplingFamily) (q : ℕ) :=
  Icc (fam.lo + ((q:ℝ)+2)⁻¹) (fam.hi - ((q:ℝ)+2)⁻¹)

theorem test_interior (fam : CouplingFamily) (q : ℕ) :
    testInterval fam q ⊆ Ioo fam.lo fam.hi := by
  intro x hx
  have h : (0:ℝ) < ((q:ℝ)+2)⁻¹ := by positivity
  exact ⟨lt_of_lt_of_le (lt_add_of_pos_right _ h) hx.1,
    lt_of_le_of_lt hx.2 (sub_lt_self _ h)⟩

def windowTests (S : Disk fam) (i : ℕ) (K : ℝ) (U : Set ℝ) : Prop :=
  ∀ q : ℕ, ∀ᶠ N in atTop, ∀ x ∈ realNodes fam N, x ∈ testInterval fam q →
    Real.exp (-(S.L i^4*K)) ≤ momentA S i N x →
      ((q:ℝ)+2)⁻¹ ≤ momentP S i N x → momentEnergy fam i N x ∈ U

theorem window_of_limits (size : PartitionSize S) (rate : CouplingRate S)
    (op : IsOpen U) (claim : ∀ x ∈ Ioo fam.lo fam.hi, ∀ c, StrictMono c → ∀ H r e,
      LimitsAt S x i c H r e → H ≤ K → e ∈ U) : windowTests S i K U := by
  intro q
  have h := thermal_window (i:=i) (K:=K) size rate isCompact_Icc (test_interior fam q)
    (by positivity : (0:ℝ) < ((q:ℝ)+2)⁻¹) op (fun x hx => claim x (test_interior fam q hx))
  exact h.mono fun _ hN y _ => hN y

theorem window_at_limit (size : PartitionSize S) (rate : CouplingRate S)
    {x H r e : ℝ} {c : ℕ → ℕ} (hx : x ∈ Ioo fam.lo fam.hi)
    (hc : StrictMono c) (lim : LimitsAt S x i c H r e) (low : H < K)
    (closed : IsClosed U) (tests : windowTests S i K U) : e ∈ U := by
  obtain ⟨d,hd,⟨D⟩⟩ := physical_montel S i c size rate
  obtain ⟨a,p,eq⟩ := D.realized size rate hx hd lim
  have ha : 0 < (D.A x).re := a ▸ Real.exp_pos _
  have hp : 0 < (D.P x).re := p ▸ mul_pos lim.pos ha
  have v : 0 < S.L i^4 := pow_pos (side_pos _ _) _
  have cut : Real.exp (-(S.L i^4*K)) < (D.A x).re := by
    rw [a,Real.exp_lt_exp,neg_lt_neg_iff]
    exact mul_lt_mul_of_pos_left low v
  obtain ⟨q,⟨q₁,q₂⟩,q₃⟩ := (((inverse_depth.eventually
    (gt_mem_nhds (sub_pos.mpr hx.1))).and
    (inverse_depth.eventually (gt_mem_nhds (sub_pos.mpr hx.2)))).and
    (inverse_depth.eventually (gt_mem_nhds hp))).exists
  have int : testInterval fam q ∈ 𝓝 x :=
    Icc_mem_nhds (by linarith only [q₁]) (by linarith only [q₂])
  have h := Ioo_subset_Icc_self hx
  let u (j : ℕ) := sampled fam (c (d j)) x
  have mono := hc.comp hd
  have hu : Tendsto u atTop (𝓝 x) := (sampled_limit fam x h).comp mono.tendsto_atTop
  have su : ∀ j, u j ∈ fam.I := fun _ => nodes_inside fam _ (sampled_mem fam _ x h)
  obtain ⟨fa,fp⟩ := D.finite size mono h hu su
  have fe := D.finite_energy size rate mono hx ha hp hu su
  rw [←eq]
  apply closed.mem_of_tendsto fe
  filter_upwards [mono.tendsto_atTop.eventually (tests q),hu.eventually int,
    fa.eventually (le_mem_nhds cut),fp.eventually (le_mem_nhds q₃)] with j test ix aj pj
  exact test _ (sampled_mem fam _ x h) ix aj pj

#print axioms XuGap.SelectedSector.testInterval
#print axioms XuGap.SelectedSector.test_interior
#print axioms XuGap.SelectedSector.windowTests
#print axioms XuGap.SelectedSector.window_of_limits
#print axioms XuGap.SelectedSector.window_at_limit
end XuGap.SelectedSector
