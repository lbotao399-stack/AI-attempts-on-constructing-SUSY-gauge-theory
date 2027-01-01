import LatticeLinks.Plaquette

/-! Actual trisection, with the old longitudinal transport on the last child. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open WilsonCompare IndexTransport
open AffineLinks IndexFour
namespace LatticeLinks

variable {X : Type} (S : Sites X) (μ : Fin 4) (U : Links X)

def line (x : X) (i : Fin 4) (t : ℝ) :=
  point (U (x,i)) (upper S μ U x i) t

def links : Links (X × Fin 3) := fun p =>
  if p.2 = μ then if p.1.2 = 2 then U (p.1.1, μ) else 1
  else line S μ U p.1.1 p.2 ((p.1.2:ℝ)/3)

theorem on_axis (x : X) (k : Fin 3) :
    links S μ U ((x,k),μ) = if k = 2 then U (x,μ) else 1 := by
  simp [links]

theorem beside {i : Fin 4} (hi : i ≠ μ) (x : X) (k : Fin 3) :
    links S μ U ((x,k),i) = line S μ U x i ((k:ℝ)/3) := by
  simp [links,hi]

theorem step_axis (x : X) (k : Fin 3) :
    (S.split μ).step μ (x,k) = forward S μ (x,k) := by
  simp [Sites.split]

theorem step_off {i : Fin 4} (hi : i ≠ μ) (x : X) (k : Fin 3) :
    (S.split μ).step i (x,k) = (S.step i x,k) := by
  simp [Sites.split,hi]

theorem height (k : Fin 3) : (k:ℝ)/3 ∈ Icc (0:ℝ) 1 := by
  fin_cases k <;> norm_num

theorem start (x : X) (i : Fin 4) : line S μ U x i 0 = U (x,i) :=
  point_zero _ _

theorem finish (x : X) (i : Fin 4) : line S μ U x i 1 = upper S μ U x i :=
  point_one _ _

end LatticeLinks

#print axioms LatticeLinks.on_axis
#print axioms LatticeLinks.beside
#print axioms LatticeLinks.step_axis
#print axioms LatticeLinks.step_off
#print axioms LatticeLinks.height
#print axioms LatticeLinks.start
#print axioms LatticeLinks.finish
