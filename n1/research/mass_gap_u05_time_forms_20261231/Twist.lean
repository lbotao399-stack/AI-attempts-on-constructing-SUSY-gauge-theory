import TimeForms.Slide

/-! Antiperiodic trace law for every matrix and arbitrary free algebra blocks. -/
noncomputable section
namespace TimeForms
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}
variable {n : ℕ} [NeZero n]

def twist (n : ℕ) [NeZero n] : Obs n →ₐ[ℂ] Obs n :=
  FreeAlgebra.lift ℂ (fun j : Slot n => -FreeAlgebra.ι ℂ j)

theorem twist_slot (j : Slot n) :
    twist n (FreeAlgebra.ι ℂ j) = -FreeAlgebra.ι ℂ j := by simp [twist]

theorem trace_law (M : Op n) (X Y : Obs n) :
    berezinOf M (X * twist n Y) = berezinOf M (Y * X) := by
  induction Y using FreeAlgebra.induction generalizing X with
  | grade0 r => rw [AlgHom.commutes, Algebra.commutes]
  | grade1 j => rw [twist_slot,slide_slot]
  | add a b ha hb => rw [map_add, mul_add, add_mul, map_add, map_add, ha, hb]
  | mul a b ha hb => rw [map_mul (twist n), ← mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

theorem trace_expect (β m : ℝ) (X Y : Config n → Obs n) :
    expect β m (fun U => X U * twist n (Y U)) = expect β m (fun U => Y U * X U) := by
  simp only [expect, berezin_eq, trace_law]

#print axioms TimeForms.twist
#print axioms TimeForms.twist_slot
#print axioms TimeForms.trace_law
#print axioms TimeForms.trace_expect

end TimeForms
end
