import SelectedSector.PairedShift

/-! The forward displacement is used also at negative arguments.
Do not use the extension of the real family outside its interval. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Energy LatticeDag.BoundsSplit

open ActualFiniteSU2OverlapU01 ActualU03TrajectoryPacket948
open ActualU03FixedTrajectory948 ActualU03FitReality948 ActualU03UniformFit948

variable (B : EveryDepth) {K : ℕ}


theorem EveryDepth.forward {R : ℝ} {X U : Type*} {H : RawHistory X U}
    (hR : 0 < R) (radius : ∀ i N, R ≤ (B.fit i N).packet.r 0/8)
    (hK : 0 < K)
    (hl : 2*B.Cg + 2*B.Cf + 8*B.E + 2 ≤ 3 / Real.pi^2 * (K * Real.log B.P.L₁))
    (hr : 3 / Real.pi^2 * (K * Real.log B.P.L₁) + (2*B.Cg + 2*B.Cf + 8*B.E) + 1 ≤ R/8)
    (delay : ∀ i N, ∀ j < K, (B.fit i (N+K)).packet.d j ≤ (K:ℝ)⁻¹)
    (inside : ∀ i N, ∀ z : ℂ, ‖z‖ ≤ (B.fit i (N+K)).packet.r 0/8 →
      restrictFit N K (solved (B.fit i (N+K)).packet z) ∈
        box (B.fit (i+B.l*K) N).packet.c (B.fit (i+B.l*K) N).packet.R)
    (compute : ∀ i N, H.computes B.P B.κ i (B.fit i N).packet)
    (i N : ℕ) (y : ℝ) (hy : |y| ≤ R/8) :
    ∃ t : ℝ, |t| ≤ R/4 ∧
      fitReading (B.fit (i+B.l*K) N).packet (Fin.last N) B.κ t =
        fitReading (B.fit i (N+K)).packet (Fin.last (N+K)) B.κ y := by
  let Q := (B.fit i (N+K)).packet
  let s := sharedLevel K (0 : Fin (N+1))
  have he := B.prefix_budget hK delay i N
  have h : |y| ≤ Q.r 0/8 := hy.trans ((by linarith only [hR] : R/8 ≤ R).trans (radius _ _))
  have h₁ : 1 ≤ 3/Real.pi^2*(K*Real.log B.P.L₁) - (2*B.Cg+2*B.Cf+8*B.E)
      - ∑ j ∈ Finset.range K, Q.d j := by unfold Q; linarith only [he,hl]
  have h₂ := drift_interval Q s (B.stationary K i N) h₁ (add_le_add le_rfl he) h
  have ht : |displacementAt Q s y| ≤ R/4 := by
    rw [abs_le] at hy ⊢
    constructor <;> linarith only [hy,h₂,hr,hR]
  refine ⟨_,ht,?_⟩
  exact RawHistory.matched B.scale (compute (i+B.l*K) N) (compute i (N+K))
    ((B.fit _ _).base.trans (B.fit _ _).base.symm)
    (B.fit _ _).centered (B.fit _ _).realCorrection
    (ht.trans ((by linarith only [hR] : R/4 ≤ R).trans (radius _ _))) h
    (inside i N _ (by simpa using h)) rfl

#print axioms XuGap.SelectedSector.EveryDepth.forward
end XuGap.SelectedSector
