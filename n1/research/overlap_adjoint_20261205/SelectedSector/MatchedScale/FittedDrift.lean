import SelectedSector.PrefixWindow

/-! Locate the shifted displacement in the longer box alone.
No relation between corrections of two boxes is used. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Energy LatticeDag.BoundsSplit

open ActualFiniteSU2OverlapU01 ActualU03TrajectoryPacket948
open ActualU03FixedTrajectory948 ActualU03FitReality948 ActualU03UniformFit948

variable (B : EveryDepth) {K : ℕ}

theorem EveryDepth.move (hK : 0 < K)
    (hl : 2*B.Cg + 2*B.Cf + 8*B.E + 2 ≤ 3 / Real.pi^2 * (K * Real.log B.P.L₁))
    (delay : ∀ i N, ∀ j < K, (B.fit i (N+K)).packet.d j ≤ (K:ℝ)⁻¹)
    (i N : ℕ) {δ : ℝ} (hδ : δ ∈ Icc
      (B.lo + (3 / Real.pi^2 * (K * Real.log B.P.L₁) + (2*B.Cg + 2*B.Cf + 8*B.E) + 1)) B.hi) :
    ∃ t ∈ Icc (δ-(3 / Real.pi^2 * (K * Real.log B.P.L₁) +
        (2*B.Cg + 2*B.Cf + 8*B.E) + 1)) δ, t ∈ Icc B.lo B.hi ∧ 1 ≤ δ-t ∧
      displacementAt (B.fit i (N+K)).packet (sharedLevel K (0 : Fin (N+1))) t = δ := by
  let c := 3 / Real.pi^2 * (K * Real.log B.P.L₁) + (2*B.Cg + 2*B.Cf + 8*B.E) + 1
  let q := (B.fit i (N+K)).packet
  let s := sharedLevel K (0 : Fin (N+1))
  have hc : 0 ≤ c := by unfold c; linarith only [hl,B.slack_nonneg]
  have sub : Icc (δ-c) δ ⊆ Icc B.lo B.hi :=
    Icc_subset_Icc (by linarith only [show B.lo + c ≤ δ from hδ.1]) hδ.2
  have room : ∀ t ∈ Icc (δ-c) δ, |t| ≤ q.r 0/8 :=
    fun t ht => B.room _ _ _ (sub ht)
  have step (t : ℝ) (ht : t ∈ Icc (δ-c) δ) :
      t + 1 ≤ displacementAt q s t ∧ displacementAt q s t ≤ t+c := by
    have he := B.prefix_budget hK delay i N
    apply drift_interval q s (B.stationary K i N) _ _ (room _ ht)
    · change 1 ≤ _ - (∑ j ∈ Finset.range K, (B.fit i (N+K)).packet.d j)
      linarith only [he,hl]
    · exact add_le_add le_rfl he
  obtain ⟨t,⟨ht,e⟩,_⟩ := displacement_inverse q s hc room step
  exact ⟨t,ht,sub ht,by linarith only [(step t ht).1,e],e⟩

#print axioms XuGap.SelectedSector.EveryDepth.move
end XuGap.SelectedSector
