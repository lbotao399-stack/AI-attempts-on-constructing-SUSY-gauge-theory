import ChargeLimit.CrossJet
import ChargeLimit.CloverLoop

/-! Cyclically re-root a signed square without changing its size.
All four terms of the clover therefore obey the actual cutoff. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Cross
open Minor (Cover)
variable {N : ℕ+} {X Y : Grassmann N} {b c d f ρ : ℝ}

open Finite (MatrixZ letters mixed)
open MassBound (price row bill)
variable {t β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}

open Clover (loop step link)

lemma roll (U : GaugeField N) (x : Lattice N) (i j : Fin 4) (s t : Bool) :
    loop U x i j s t = link U x i s * loop U (x+step i s) j i t (!s) *
      (link U x i s)⁻¹ := by
  have e : x+step i s+step j t = x+step j t+step i s := add_right_comm _ _ _
  rw [loop,loop,e,Clover.link_back,Clover.link_back,Clover.step_back,add_neg_cancel_right]
  group

lemma rotate (U : GaugeField N) (x : Lattice N) (i j : Fin 4) (s t : Bool) :
    Paper.size (loop U x i j s t) = Paper.size (loop U (x+step i s) j i t (!s)) := by
  rw [roll,size_conj]

theorem loop_small {U : GaugeField N} (hc : IsCutoff κ) (hu : wilsonWeight β κ U ≠ 0)
    (x : Lattice N) {i j : Fin 4} (h : i ≠ j) (s t : Bool) :
    Paper.size (loop U x i j s t) ≤ 1/1000 := by
  cases s <;> cases t
  · exact wilson_small hc hu x i j h
  · rw [Clover.reverse,size_inv,rotate]
    exact wilson_small hc hu _ i j h
  · rw [rotate]
    exact wilson_small hc hu _ j i h.symm
  rw [rotate,rotate]
  exact wilson_small hc hu _ i j h

end ChargeLimit.Cross
