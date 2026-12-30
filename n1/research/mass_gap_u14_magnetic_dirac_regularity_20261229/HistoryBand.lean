import Regularity.HistoryIdentity

/-!
# A single transport from the original history to the raw terminal projector
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open XuGap.ActualStationaryHistoryProvider948 XuGap.ActualStationaryCountableNative948
open XuGap.ActualStationaryHistoryNativeBand948
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualMagneticGraphProjector
open XuGap.ActualMagneticGraphClosure
open XuGap.ActualFiniteSU2OverlapU01 (Config)
variable {Hist Λ : Type*} {n : ℕ} [NeZero n] {W C : ℝ} {A : Config n}
variable {r : OriginalHistory Hist} {p : PatchChoice} {j : ℕ}
local notation "Rows" => Matrix (FullIndex n) (FullIndex n) ℂ


theorem history_graph (z : Hist) (hv : r.valid z) (hC : 0 ≤ C)
    (w : p.late (historyPrice r C) C n) (q : A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4))
    (j : ℕ) (rows : NativeRows n Λ (r.terminalCost z) r.a (C*(n:ℝ)⁻¹^2) 1)
    (hG : jReal (jMatrix n) (graphC (occupiedNative j (seam A)) rows.raw)) :
    let H := occupiedNative j (seam A)
    Nonempty (Stationary (XuGap.ActualStationaryGraphReality948.spinAverage rows.raw) (historyPrice r C)) ∧
    graphC H (XuGap.ActualStationaryGraphReality948.spinAverage rows.raw) = graphC H rows.raw := by
  have d := history_small w.2.2
  have x := actual_occupied_real r C j p.p.le (p.loops n A q) w.2.1
  exact ⟨⟨actual_history_stationary r z hv C hC d rows _ x hG⟩,
    (r.native_read z hv n C hC d rows _ x hG).2.2.2.1⟩

theorem raw_witness (z : Hist) (hv : r.valid z) (hC : 0 ≤ C)
    (w : p.late (historyPrice r C) C n) (q : A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4))
    (j : ℕ) (rows : NativeRows n Λ (r.terminalCost z) r.a (C*(n:ℝ)⁻¹^2) 1)
    (hG : jReal (jMatrix n) (graphC (occupiedNative j (seam A)) rows.raw)) :
    Witness p.s p.c j (3^p.j) A rows.raw (terminalGraph j A rows.raw) ∧
    ∃ b : Band A (totalPrice p.D (historyPrice r C)),
      b.H = sampledH j (seam A) ∧ b.C₀ = sampledC j A rows.raw ∧
      b.width = j ∧ terminalGraph j A rows.raw = b.F := by
  obtain ⟨⟨u⟩,v⟩ := history_graph z hv hC w q j rows hG
  have y := p.loops n A q
  refine ⟨witness_identity v (chosen_graph w q j u),sampledBand j p.p.le y w.2.1 u,?_⟩
  obtain ⟨b,c,d⟩ := sampled_fields j p.p.le y w.2.1 u
  obtain ⟨x,e⟩ := graph_identity v
  exact ⟨b,c.trans x,d,e.symm.trans (terminal_graph j p.p.le y w.2.1 u)⟩

#print axioms XuGap.MagneticGrid.Regularity.history_graph
#print axioms XuGap.MagneticGrid.Regularity.raw_witness

end XuGap.MagneticGrid.Regularity
