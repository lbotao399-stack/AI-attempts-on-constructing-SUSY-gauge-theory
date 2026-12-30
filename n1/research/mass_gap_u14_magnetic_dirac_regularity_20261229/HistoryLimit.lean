import Regularity.HistoryBand
import CellTerminal

/-!
# Cutoff and period threshold uniform over all admitted histories and raw native rows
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


open XuGap.MagneticFock947 XuGap.ActualMagneticGraphBound
variable {x y : CellSpace} {h k : C(UnitBox,ℝ)} {ε : ℝ}

def identifies (p : PatchChoice) (W : ℝ) (A : Config n) (j : ℕ) (G : Rows)
    (h k : C(UnitBox,ℝ)) (x y : CellSpace) (ε : ℝ) : Prop :=
  let F := terminalGraph j A G
  Witness p.s p.c j (3^p.j) A G F ∧
  ‖modeProjection F-limitingProjection p.s‖ ≤ readRate p.s (totalPrice p.D W)*(n:ℝ)⁻¹ ∧
  ∀ u v, PairedRead F u v → ‖modeRead h k u v-continuumPair h k x y‖ < ε

theorem history_identification (p : PatchChoice) (r : OriginalHistory Hist)
    (hC : 0 ≤ C) (f : FixedLines p.s x y) (h k : C(UnitBox,ℝ)) (e : 0 < ε) :
    ∃ L : ℕ, ∀ i l : ℕ, L ≤ l → ∀ n : ℕ, ∀ [NeZero n], n = 32*3^i*3^l →
    p.late (historyPrice r C) C n ∧
    ∀ A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4), ∀ j : ℕ,
    ∀ z : Hist, r.valid z →
    ∀ rows : NativeRows n Λ (r.terminalCost z) r.a (C*(n:ℝ)⁻¹^2) 1,
    jReal (jMatrix n) (graphC (occupiedNative j (seam A)) rows.raw) →
      identifies p (historyPrice r C) A j rows.raw h k x y ε := by
  obtain ⟨L,w⟩ := terminal_read (p:=p) f (historyPrice r C) C h k e
  refine ⟨L,?_⟩
  intro i l a n _ b
  obtain ⟨t,u⟩ := w i l a n b
  refine ⟨t,?_⟩
  intro A q j z hv rows hG
  obtain ⟨⟨v⟩,d⟩ := history_graph z hv hC t q j rows hG
  obtain ⟨w₁,w₂⟩ := u A q j _ v
  refine ⟨witness_identity d w₁,?_⟩
  rw [←(graph_identity d).2]
  exact w₂

#print axioms XuGap.MagneticGrid.Regularity.identifies
#print axioms XuGap.MagneticGrid.Regularity.history_identification

end XuGap.MagneticGrid.Regularity
