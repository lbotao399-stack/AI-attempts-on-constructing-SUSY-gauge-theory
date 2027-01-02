import ExactContacts.SiteAction

/-!
# The central magnetic sign can affect the fundamental plaquette only at a double crossing
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open XuGap.MagneticGrid
open Curvature

def periodic (P : Bool) (U : Config n) : Config n := if P then seam U else U

omit [NeZero n] in
theorem periodic_cont (P : Bool) : Continuous (periodic (n:=n) P) := by
  cases P
  · exact continuous_id
  exact continuous_pi fun l => (continuous_apply l).mul continuous_const

omit [NeZero n] in
theorem periodic_left (P : Bool) (A U : Config n) : periodic P (A*U) = A * periodic P U := by
  cases P
  · rfl
  funext l
  exact mul_assoc _ _ _

def corner (x : Site n) := (coord x 0).val+1 = n ∧ (coord x 1).val+1 = n

omit [NeZero n] in
theorem no_wind {x : Site n} {j : Fin 4} (h : (coord x j).val+1 ≠ n) (i : Fin 4) :
    wind x i j = 0 := by
  by_cases a : i = j
  · subst i; rw [wind,if_neg h];rfl
  unfold wind
  split
  · exact Pi.single_eq_of_ne (Ne.symm a) _
  rfl

theorem periodic_face (P : Bool) (U : Config n) (x : Site n)
    (h : ¬ corner x) {i j : Fin 4} (a : i ≠ j) :
    plaquette (periodic P U) x i j = Curvature.face P U x i j := by
  cases P
  · rfl
  have v : crossing (wind x i) (wind x j) = 1 := by
    rcases not_and_or.mp h with t|t
    · simp [crossing,no_wind t]
    simp [crossing,no_wind t]
  change plaquette (seam U) x i j = plaquette (Magnetic.lift U) (Magnetic.embed x) i j
  rw [plaquette_conversion _ _ _ _ a,v,one_mul,Marked.square_eq]

end ExactContacts.Fluctuation
