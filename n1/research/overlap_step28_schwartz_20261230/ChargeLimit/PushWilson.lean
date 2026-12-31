import ChargeLimit.PushCarries
import ChargeLimit.WardBalance
import ChargeLimit.CutoffPartition

/-! The weighted pushdown is literally the paper numerator. For the Wilson
family the reduced partition function is nonzero at every cutoff. -/

noncomputable section
open Paper MeasureTheory Filter Set Module
open scoped Topology
namespace ChargeLimit.Push
open Equation
variable {N : ℕ+} {r : Bool} {e : Edge N} {a : Fin 3}

variable {cut : Lattice N} {w : Weight N} {O A B : Mark N}
variable {R S : GaugeField N → Grassmann N} {c : SU2 → ℝ} {β : ℝ}

def integral (R : Coarse N) := ∫ V, berezinOn (R V) ∂gaugeMeasure N

def vacuum (N : ℕ+) (β : ℝ) (hc : IsCutoff c) : ℂ :=
  integral (F (opposite N) (wilsonFamily N β hc) (fun _ => 1))

def normalized (β : ℝ) (hc : IsCutoff c) (R : Coarse N) := integral R / vacuum N β hc

theorem numerator (β : ℝ) (hc : IsCutoff c)
    (ht : Tame (raw (opposite N) (wilsonFamily N β hc) O)) :
    latticeIntegral β c O = integral (F (opposite N) (wilsonFamily N β hc) O) := by
  rw [integral,F,total_coeff ht]
  simp only [read_raw]
  rfl

theorem empty_word (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    latticeIntegral (N:=N) β c (fun _ => 1) = vacuum N β hc :=
  numerator β hc (raw_tame _ _ (tame_const _))

theorem vacuum_ne (N : ℕ+) (β : ℝ) (hc : IsCutoff c) : vacuum N β hc ≠ 0 := by
  rw [← empty_word N β hc]
  exact Finite.denominator_ne β hc

theorem Carries.pair (hc : IsCutoff c)
    (h : Carries (opposite N) (wilsonFamily N β hc) O A R) :
    LatticeWard.pair β c O A = normalized β hc R := by
  rw [LatticeWard.pair,expectation,numerator β hc h.tame,funext h.value,empty_word N β hc]
  rfl

end ChargeLimit.Push
