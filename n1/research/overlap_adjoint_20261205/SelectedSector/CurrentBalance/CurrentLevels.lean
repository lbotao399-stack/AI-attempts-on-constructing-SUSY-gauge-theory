import SelectedSector.ChargeTransfer

/-! A prefix of the same current trajectory. The initial cost is expressed at the first level. Only one-step upper estimates on the entries, never a terminal lower bound, are required. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

structure CurrentLevels (L G : ℝ) (n : ℕ) where
  level : ℕ → ProbeScale
  M : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  u : ℕ → Fin 2 → ℂ
  cost : 0 < G
  ratio : 3 ≤ L
  initial : 1 ≤ G*((level 0).wave * rowSize (u 0))
  spacing : ∀ j < n, (level (j+1)).spacing = (level j).spacing/L
  fixed : ∀ j < n, (level (j+1)).gluino = (level j).gluino
  threshold : ∀ j < n, 2*(level (j+1)).curvature ≤ 3*(level j).curvature
  letters : ∀ j < n, L^7*matrixSize (M j) ≤ 4
  lift : ∀ j < n, u j = (L^4:ℝ) • (M j).mulVec (u (j+1))

variable {L G a : ℝ} {n : ℕ}

theorem CurrentLevels.prefix (v : CurrentLevels L G n) (j : ℕ) (h : j ≤ n) :
    1 ≤ G * (L^2)^j * ((v.level j).wave * rowSize (v.u j)) := by
  induction j with
  | zero => simpa using v.initial
  | succ j ih =>
    have h' : j < n := h
    have hn := v.cost
    have step := transfer_lower v.ratio (v.spacing j h') (v.fixed j h')
      (v.threshold j h') (v.letters j h') (v.u (j+1))
    rw [←v.lift j h'] at step
    rw [pow_succ,←mul_assoc G,mul_assoc (G*_) (L^2)]
    exact (ih (Nat.le_of_lt h')).trans (mul_le_mul_of_nonneg_left step (by positivity))

open LatticeGap LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr} {U : Fin 4 → TimeCurrent D} {i N : ℕ}

theorem CurrentLevels.calibration (v : CurrentLevels L G n) (p : ChargeProbe U i)
    (scale : p.level = v.level n) (hs : p.s = v.u n 0) (ht : p.t = v.u n 1)
    (test : p.atCutoff a N) : 6 ≤ G * (L^2)^n * a := by
  have h := (p.lower test).2
  rw [scale,hs,ht] at h
  have b : 6*((v.level n).wave*rowSize (v.u n)) ≤ a := by
    rw [←mul_assoc,rowSize]
    exact h
  have hg := v.cost
  have z := mul_le_mul_of_nonneg_left b (show 0 ≤ G*(L^2)^n by positivity)
  linarith only [v.prefix n le_rfl,z]

#print axioms XuGap.SelectedSector.CurrentLevels
#print axioms XuGap.SelectedSector.CurrentLevels.prefix
#print axioms XuGap.SelectedSector.CurrentLevels.calibration
end XuGap.SelectedSector
