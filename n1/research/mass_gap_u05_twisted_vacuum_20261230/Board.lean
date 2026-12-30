import TwistedVacuum.Product

/-! Boundary data live on the two cuts, with an exit isometry. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
variable {n : ℕ} [NeZero n]
variable {a μ ν : Fin 4} {x : Site n}


abbrev meeting (a μ ν : Fin 4) : Prop := μ = a ∨ ν = a

abbrev crossing (a : Fin 4) (x : Site n) (μ ν : Fin 4) : Prop := meeting a μ ν ∧ border a x

def board (a : Fin 4) (U : Config n) : Table n SU2 :=
  fun x μ ν => U (if last a x then advance x a else x, if μ = a then ν else μ)

def rotate (a : Fin 4) (S : Axes) (u : Table n SU2) : Table n SU2 :=
  fun x μ ν => glue S x a (u x μ ν)

def tiles (β : ℝ) (a : Fin 4) (u v : Table n SU2) : Table n ℝ :=
  fun x μ ν => if crossing a x μ ν then face β (u x μ ν) (v x μ ν) else 1

def across (β : ℝ) (a : Fin 4) (u v : Table n SU2) : ℝ := allFaces (tiles β a u v)

omit [NeZero n] in
theorem rotate_twice (a : Fin 4) (S : Axes) (u : Table n SU2) :
    rotate a S (rotate a S u) = u := by
  funext x μ ν
  unfold rotate glue
  split
  · exact turn_twice a _
  · rfl

omit [NeZero n] in
theorem rotate_erase (a : Fin 4) (S : Axes) (u : Table n SU2) :
    rotate a (S.erase a) u = u := by
  funext x μ ν
  rw [rotate,no_glue (Finset.not_mem_erase _ _) x]
  rfl

omit [NeZero n] in
theorem across_rotate (β : ℝ) (a : Fin 4) (S : Axes) (u v : Table n SU2) :
    across β a (rotate a S u) (rotate a S v) = across β a u v := by
  apply allFaces_congr
  intro x μ ν _
  unfold tiles
  split
  · unfold rotate glue
    split
    · exact turn_face _ _ _ _
    · rfl
  · rfl

omit [NeZero n] in
theorem across_positive {β : ℝ} (hb : 0 ≤ β) (a : Fin 4) {ι : Type} [Fintype ι]
    (x : ι → Table n SU2) : Multiplier fun i j => across β a (x i) (x j) := by
  apply allFaces_multiplier (fun i j => tiles β a (x i) (x j))
  intro y μ ν
  unfold tiles
  by_cases h : crossing a y μ ν
  · simp only [if_pos h]
    exact face_positive hb (fun i => x i y μ ν)
  · simp only [if_neg h]
    exact constant zero_le_one

omit [NeZero n] in
theorem reflection {β : ℝ} (hb : 0 ≤ β) (a : Fin 4) (S : Axes) :
    Reflection (across (n := n) β a) (rotate a S) where
  symm u v := by
    apply allFaces_congr
    intro x μ ν _
    unfold tiles
    split
    · exact face_symm _ _ _
    · rfl
  positive x := (across_positive hb a x).positive
  isometry := across_rotate β a S
  adjoint u v := by rw [← across_rotate β a S (rotate a S u) v,rotate_twice]

#print axioms TwistedVacuum.meeting
#print axioms TwistedVacuum.crossing
#print axioms TwistedVacuum.board
#print axioms TwistedVacuum.rotate
#print axioms TwistedVacuum.tiles
#print axioms TwistedVacuum.across
#print axioms TwistedVacuum.rotate_twice
#print axioms TwistedVacuum.rotate_erase
#print axioms TwistedVacuum.across_rotate
#print axioms TwistedVacuum.across_positive
#print axioms TwistedVacuum.reflection

end TwistedVacuum
end
