import ExactContacts.MatrixSection
import XuGap.ActualMicroscopicRowsU01

/-!
# The exact link degree of each primitive in the U01 scalar projection
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {D : ℝ → ℝ} {V : ℝ → Config n}

omit [NeZero n] in
theorem adjoint_section (h : Quadratic D) (u : Curve D V) (l : Link n) (i j : Fin 3) :
    Section D 2 fun t => (adjColor (V t l) i j:ℂ) := by
  simp only [adjColor,Complex.ofReal_mul]
  exact ((((u l).left h (colorBasis i)).right h (colorBasis j)).mul (u l).starred).trace.scale _

theorem edge_section (u : Curve D V) (x : Site n) (s : Step) :
    Plane D 1 fun t => edge (V t) x s := by
  unfold edge
  split
  · exact u _
  exact (u _).starred

theorem loop_section (h : Quadratic D) (u : Curve D V) (x : Site n) (l : List Step) :
    Plane D l.length fun t => holonomy (V t) x l := by
  induction l generalizing x with
  | nil => exact Plane.const h 0 1
  | cons s ss ih =>
    rw [List.length_cons,add_comm]
    exact (edge_section u x s).mul (ih (move x s))

theorem clover_section (h : Quadratic D) (u : Curve D V) (x : Site n) (μ ν : Fin 4) :
    Plane D 4 fun t => clover (V t) x μ ν := by
  have z (p : Fin 4) : Plane D 4 fun t => holonomy (V t) x (cloverLeaves μ ν p) := by
    have e := loop_section h u x (cloverLeaves μ ν p)
    rwa [show (cloverLeaves μ ν p).length = 4 by fin_cases p <;> rfl] at e
  exact (Plane.sum _ (fun p t => holonomy (V t) x (cloverLeaves μ ν p) -
    star (holonomy (V t) x (cloverLeaves μ ν p))) fun p _ => (z p).sub (z p).starred).scale _

theorem curvature_section (h : Quadratic D) (u : Curve D V)
    (x : Site n) (μ ν : Fin 4) (i : Fin 3) :
    Section D 4 fun t => (curvatureCoord (V t) x μ ν i : ℂ) := by
  simp only [curvatureCoord,Complex.ofReal_mul]
  exact ((clover_section h u x μ ν).left h (physicalGenerator i)).trace.scale _

end ExactContacts.Fluctuation
