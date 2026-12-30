import SelectedSector.DoubleRead
import SelectedSector.PlaneIntegral

/-! One gauge-fixed half with a finite occupation basis. The two
integrals use the same internal links, plane, matrices and crossing
operators. Change only the exit link rotation and the exit signs. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.L2OpNorm

structure HaarPlane where
  links : ℕ
  faces : ℕ
  slots : ℕ
  channels : ℕ
  D : (Fin links → SU2) → Fin faces → SU2
  measurable : Measurable D
  exit : Fin faces → Bool
  color : Fin channels → Option (Fin 3)
  filled : Fin slots → Bool
  parity : HalfMatrix (Fin links → SU2) (Fin slots → Bool)
  involution : parity*parity = 1
  inside : HalfMatrix (Fin links → SU2) (Fin slots → Bool)
  even : inside ∈ stripe parity false
  edge : Fin channels → HalfMatrix (Fin links → SU2) (Fin slots → Bool)
  odd : ∀ k, edge k ∈ stripe parity true
  bra : HalfMatrix (Fin links → SU2) (Fin slots → Bool)
  ket : HalfMatrix (Fin links → SU2) (Fin slots → Bool)

variable (P : HaarPlane)

def HaarPlane.measure := Measure.pi (fun _ : Fin P.links => gaugeHaar)

def HaarPlane.plane := doubleEmbedding P.parity P.involution

def HaarPlane.element (u : ℝ) (C : BothMatrix (Fin P.links → SU2) (Fin P.slots → Bool)) :=
  doubleRead P.filled P.filled P.bra P.ket
    (NormedSpace.exp ℝ (u • (P.plane.left P.inside + P.plane.right P.inside + C)))

def HaarPlane.before (β u : ℝ) (j : Fin 4) : ℂ := by
  letI : IsFiniteMeasure P.measure := by unfold measure; infer_instance
  exact cutFunctional P.measure β P.measurable P.measurable
    (P.element u (P.plane.boundary j P.color P.edge).1)

def HaarPlane.after (β u : ℝ) (j : Fin 4) : ℂ := by
  letI : IsFiniteMeasure P.measure := by unfold measure; infer_instance
  exact cutFunctional P.measure β P.measurable
    (turn_measurable P.measurable (boundaryRotation j P.exit))
    (P.element u (P.plane.boundary j P.color P.edge).2)

theorem HaarPlane.bound {β u : ℝ} (hb : 0 ≤ β) (hu : 0 ≤ u) (j : Fin 4) :
    ‖P.after β u j‖ ≤ (P.before β u j).re := by
  letI : IsFiniteMeasure P.measure := by unfold measure; infer_instance
  exact P.plane.integral_bound (μ:=P.measure) hb hu P.measurable j P.exit P.color
    (x:=P.edge) (a:=P.inside) P.odd P.even
    (doubleRead P.filled P.filled P.bra P.ket)
    (double_factor P.parity P.involution P.filled P.filled P.bra P.ket)

#print axioms XuGap.SelectedSector.HaarPlane
#print axioms XuGap.SelectedSector.HaarPlane.measure
#print axioms XuGap.SelectedSector.HaarPlane.plane
#print axioms XuGap.SelectedSector.HaarPlane.element
#print axioms XuGap.SelectedSector.HaarPlane.before
#print axioms XuGap.SelectedSector.HaarPlane.after
#print axioms XuGap.SelectedSector.HaarPlane.bound
end XuGap.SelectedSector
