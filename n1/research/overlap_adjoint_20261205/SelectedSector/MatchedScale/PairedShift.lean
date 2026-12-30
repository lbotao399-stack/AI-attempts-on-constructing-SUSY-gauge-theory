import SelectedSector.FittedDrift
import SelectedSector.PairedMatching

/-! Match the actual bare values through the two normalized kinetic
tests. The interval for the inverse is fixed from the stationary data
before any displacement is chosen. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Energy LatticeDag.BoundsSplit

open ActualFiniteSU2OverlapU01 ActualU03TrajectoryPacket948
open ActualU03FixedTrajectory948 ActualU03FitReality948 ActualU03UniformFit948

variable (B : EveryDepth) {K : ℕ}

theorem EveryDepth.pairedShift {X U : Type*} {H : RawHistory X U} (hK : 0 < K)
    (hl : 2*B.Cg + 2*B.Cf + 8*B.E + 2 ≤ 3 / Real.pi^2 * (K * Real.log B.P.L₁))
    (delay : ∀ i N, ∀ j < K, (B.fit i (N+K)).packet.d j ≤ (K:ℝ)⁻¹)
    (inside : ∀ i N, ∀ z : ℂ, ‖z‖ ≤ (B.fit i (N+K)).packet.r 0/8 →
      restrictFit N K (solved (B.fit i (N+K)).packet z) ∈
        box (B.fit (i+B.l*K) N).packet.c (B.fit (i+B.l*K) N).packet.R)
    (compute : ∀ i N, H.computes B.P B.κ i (B.fit i N).packet) :
    CouplingShift B.interval.family B.l K
      (3 / Real.pi^2 * (K * Real.log B.P.L₁) + (2*B.Cg + 2*B.Cf + 8*B.E) + 1) := by
  intro i N δ hδ
  have hC : 0 ≤ (3 / Real.pi^2 * (K * Real.log B.P.L₁) + (2*B.Cg + 2*B.Cf + 8*B.E) + 1) :=
    by linarith only [hl,B.slack_nonneg]
  have ha : δ ∈ Icc B.lo B.hi :=
    ⟨(le_add_of_nonneg_right hC).trans hδ.1,hδ.2⟩
  obtain ⟨t,ht,hb,_,e⟩ := B.move hK hl delay i N hδ
  have h := RawHistory.matched B.scale (compute (i+B.l*K) N) (compute i (N+K))
    ((B.fit _ _).base.trans (B.fit _ _).base.symm)
    (B.fit _ _).centered (B.fit _ _).realCorrection (B.room _ _ δ ha) (B.room _ _ t hb)
    (inside i N _ (by simpa using B.room i (N+K) t hb)) e
  have he : fitReading (B.interval.pack (i+B.l*K) N) (Fin.last N) B.interval.κ δ =
      fitReading (B.interval.pack i (N+K)) (Fin.last (N+K)) B.interval.κ t := h
  rw [B.interval.agree _ _ δ ha,B.interval.agree _ _ t hb] at he
  exact ⟨t,ht,Complex.ofReal_injective he⟩

#print axioms XuGap.SelectedSector.EveryDepth.pairedShift
end XuGap.SelectedSector
