import Regularity.Residue
import Regularity.HistoryRead

/-!
# A single finite-side bound from generated rows to a punctured continuum resolvent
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

def probePoint (s : Selection) (n : ℕ) : ℂ := ((s.ε/96 / ((n:ℝ)+1) : ℝ) : ℂ)

theorem probe_norm (s : Selection) (n : ℕ) :
    ‖probePoint s n‖ = s.ε/96 / ((n:ℝ)+1) := by
  have h := s.shift.1
  rw [probePoint,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

theorem probe_nonzero (s : Selection) (n : ℕ) : probePoint s n ≠ 0 := by
  have h := s.shift.1
  rw [←norm_pos_iff,probe_norm]
  positivity

theorem probe_inside (s : Selection) (n : ℕ) [NeZero n] :
    ‖probePoint s n‖ < s.ε/96 := by
  have h := s.shift.1
  have y : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [probe_norm,div_lt_iff₀ (by positivity)]
  nlinarith

def poleSample (s : Selection) (n : ℕ) [NeZero n] :=
  probePoint s n • resolventMap (probe_inside s n)

theorem pole_rate (s : Selection) (n : ℕ) [NeZero n] :
    ‖poleSample s n - limitingProjection s‖ ≤ (n:ℝ)⁻¹ := by
  have h := s.shift.1
  have y : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  refine (residue_rate (probe_inside s n) (probe_nonzero s n)).trans_eq ?_
  have v := sub_pos.mpr (probe_inside s n)
  rw [div_eq_iff v.ne',probe_norm]
  field_simp
  ring

theorem identifies.pole {G : Rows} (t : identifies p W A j G h k x y ε) :
    ‖modeProjection (terminalGraph j A G) - poleSample p.s n‖ ≤
      (readRate p.s (totalPrice p.D W)+1)*(n:ℝ)⁻¹ := by
  have u := pole_rate p.s n
  rw [norm_sub_rev] at u
  rw [add_mul,one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (limitingProjection p.s) _).trans
    (add_le_add t.2.1 u)

#print axioms XuGap.MagneticGrid.Regularity.probePoint
#print axioms XuGap.MagneticGrid.Regularity.probe_norm
#print axioms XuGap.MagneticGrid.Regularity.probe_nonzero
#print axioms XuGap.MagneticGrid.Regularity.probe_inside
#print axioms XuGap.MagneticGrid.Regularity.poleSample
#print axioms XuGap.MagneticGrid.Regularity.pole_rate
#print axioms XuGap.MagneticGrid.Regularity.identifies.pole

end XuGap.MagneticGrid.Regularity
