import SelectedSector.EveryDepth
import SelectedSector.TwoBoxFit

/-! Vacuum energy (15). Use the first K stationary rows, irrespective
of the remaining depth. The two bounds on the sum of the corrections
are obtained from the original delayed budgets. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Energy LatticeDag.BoundsSplit

open ActualFiniteSU2OverlapU01 ActualU03TrajectoryPacket948
variable (B : EveryDepth)

theorem EveryDepth.stationary (K i N : ℕ) :
    |(∑ j ∈ Finset.range K, ((B.fit i (N+K)).packet.m j).re) +
        3 / Real.pi^2 * (K * Real.log B.P.L₁)| ≤ 2*B.Cg + 2*B.Cf + 8*B.E :=
  (B.read i (N+K)).prefix K (Nat.le_add_left _ _)

theorem EveryDepth.slack_nonneg : 0 ≤ 2*B.Cg + 2*B.Cf + 8*B.E :=
  (abs_nonneg _).trans (B.stationary 0 0 0)

theorem EveryDepth.large_steps :
    ∀ᶠ K : ℕ in atTop, 0 < K ∧
      2*B.Cg + 2*B.Cf + 8*B.E + 2 ≤ 3 / Real.pi^2 * (K * Real.log B.P.L₁) := by
  have hn : (1:ℝ) < B.P.L₁ := by exact_mod_cast B.P.large
  have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
      (Real.log_pos hn)).const_mul_atTop (show (0:ℝ) < 3/Real.pi^2 by positivity)
  exact (eventually_gt_atTop 0).and (h.eventually_ge_atTop _)

theorem EveryDepth.prefix_budget {K : ℕ} (hK : 0 < K)
    (delay : ∀ i N, ∀ j < K, (B.fit i (N+K)).packet.d j ≤ (K:ℝ)⁻¹)
    (i N : ℕ) : (∑ j ∈ Finset.range K, (B.fit i (N+K)).packet.d j) ≤ 1 := by
  apply (Finset.sum_le_sum (fun j hj => delay i N j (Finset.mem_range.mp hj))).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

theorem EveryDepth.shift {K : ℕ} (hK : 0 < K)
    (hl : 2*B.Cg + 2*B.Cf + 8*B.E + 2 ≤ 3 / Real.pi^2 * (K * Real.log B.P.L₁))
    (delay : ∀ i N, ∀ j < K, (B.fit i (N+K)).packet.d j ≤ (K:ℝ)⁻¹)
    (align : ∀ i N, AlignedLevels (B.fit (i+B.l*K) N).packet (B.fit i (N+K)).packet) :
    CouplingShift B.interval.family B.l K
      (3 / Real.pi^2 * (K * Real.log B.P.L₁) + (2*B.Cg + 2*B.Cf + 8*B.E) + 1) := by
  apply B.interval.couplingShift B.l K (by linarith only [hl,B.slack_nonneg]) align
  intro i N
  have he := B.prefix_budget hK delay i N
  refine ⟨_,_,B.stationary K i N,?_,?_⟩
  · change 1 ≤ _ - (∑ j ∈ Finset.range K, (B.fit i (N+K)).packet.d j)
    linarith only [he,hl]
  · exact add_le_add le_rfl he

#print axioms XuGap.SelectedSector.EveryDepth.stationary
#print axioms XuGap.SelectedSector.EveryDepth.slack_nonneg
#print axioms XuGap.SelectedSector.EveryDepth.large_steps
#print axioms XuGap.SelectedSector.EveryDepth.prefix_budget
#print axioms XuGap.SelectedSector.EveryDepth.shift
end XuGap.SelectedSector
