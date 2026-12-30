import XuGap.ActualStationaryHistoryNativeBand948
import PatchChoice

/-!
# Transport all native witness data to the generated unaveraged matrix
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


theorem graph_identity {G H : Rows}
    (u : graphC (occupiedNative j (seam A)) G = graphC (occupiedNative j (seam A)) H) :
    sampledC j A G = sampledC j A H ∧ terminalGraph j A G = terminalGraph j A H := by
  constructor
  · exact congrArg pullMatrix u
  exact congrArg (fun Z => pullMatrix (graphF (occupiedNative j (seam A)) Z)) u

theorem witness_identity {G H : Rows} {s : Selection} {c : ℝ} {K : ℕ}
    (u : graphC (occupiedNative j (seam A)) G = graphC (occupiedNative j (seam A)) H)
    (w : Witness s c j K A G (terminalGraph j A G)) :
    Witness s c j K A H (terminalGraph j A H) := by
  obtain ⟨t,e⟩ := graph_identity u
  rw [←e]
  refine ⟨e,w.idempotent,w.hermitian,?_,w.rank,w.kernel,w.four,w.opposite,w.reduced,
    w.compression,w.pair,?_⟩
  · rw [←t]
    exact w.range
  rw [←t]
  exact w.signed

theorem history_small (h : 2*C ≤ n) : C*(n:ℝ)⁻¹^2 ≤ 1 := by
  have t : (1:ℝ) ≤ n := by exact_mod_cast (NeZero.pos n)
  rw [inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  nlinarith

#print axioms XuGap.MagneticGrid.Regularity.graph_identity
#print axioms XuGap.MagneticGrid.Regularity.witness_identity
#print axioms XuGap.MagneticGrid.Regularity.history_small

end XuGap.MagneticGrid.Regularity
