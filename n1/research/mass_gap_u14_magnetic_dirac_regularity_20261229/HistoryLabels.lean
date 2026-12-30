import Regularity.HistoryBand
import XuGap.ActualStationaryNativeRosterCtorRead948

/-!
# Quaternionic reality from relabelled countable mark coefficients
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


open XuGap.ActualStationaryNativeRosterCtorRead948
open XuGap.ActualStationaryNativeRosterCtor948
open XuGap.ActualStationaryNativeRosterRead948
open XuGap.ActualStationaryNativeRoster948
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCountableMarkedEval948
variable {M L R : Type*} {k : ℕ}
local notation "Index" => FullIndex n

def pairedMarks (F : Family Index M L k) (u : M → ℂ) : Prop :=
  ∀ a b : Index, ∃ σ : L ≃ L, ∀ l : L,
    F.coefficient a (jRev b) l * jSign (jRev b) = jSign a * star (F.coefficient (jRev a) b (σ l)) ∧
    (F.marks a (jRev b) l).map u = (F.marks (jRev a) b (σ l)).map (star ∘ u)

theorem star_values (u : M → ℂ) (v : List M) :
    (v.map (star ∘ u)).prod = star (v.map u).prod := by
  induction v with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.prod_cons,ih,Function.comp_apply,StarMul.star_mul]; ring

theorem paired_read (F : Family Index M L k) (u : M → ℂ) (h : pairedMarks F u) :
    jReal (jMatrix n) (F.read u) := by
  ext a b
  rw [mul_jMatrix_apply,jMatrix_apply_mul,Matrix.map_apply]
  unfold Family.read
  rw [←tsum_mul_right,tsum_star,←tsum_mul_left]
  obtain ⟨σ,t⟩ := h a b
  refine (tsum_congr ?_).trans (Equiv.tsum_eq σ _)
  intro l
  obtain ⟨c,m⟩ := t l
  dsimp only [eval]
  rw [m,star_values,StarMul.star_mul,mul_right_comm _ _ (jSign _),c]
  ring

theorem projected_reality {G : Rows}
    (w : p.late (historyPrice r C) C n) (q : A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4))
    (j : ℕ) (h : jReal (jMatrix n) G) :
    jReal (jMatrix n) (graphC (occupiedNative j (seam A)) G) := by
  have t := actual_occupied_real r C j p.p.le (p.loops _ A q) w.2.1
  exact jReal_mul _ _ _ (jReal_mul _ _ _ (jReal_sub _ _ _ (jReal_one _) t) h) t

#print axioms XuGap.MagneticGrid.Regularity.pairedMarks
#print axioms XuGap.MagneticGrid.Regularity.star_values
#print axioms XuGap.MagneticGrid.Regularity.paired_read
#print axioms XuGap.MagneticGrid.Regularity.projected_reality

end XuGap.MagneticGrid.Regularity
