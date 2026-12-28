import CayleyLink
import XuGap.NativeMagneticNeutralLift947

/-!
# Explicit links of the reflected theta perturbation

The row is x, the input is x+t eᵢ. The charged term occurs
only for i=0, and the two diagonal terms occur only for i=1,3.
The pullback reverses the third physical axis.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticPhysicalSeam947 (phase)
open XuGap.NativeMagneticNeutralLift947 (perturbPhi)

def twistAngle (k : Shift) (x : Vec) : ℝ := theta (winding k) (reflected x)
def axisWinding (j : Fin 4) : Shift := Pi.single j 1
def edgeAngle (x : Vec) (i : Fin 4) : ℝ :=
  -Real.pi * (x 0 * e i 1 - 2*x 2 * e i 3)
def chargeEntry (ε t : ℝ) (x : Vec) (i : Fin 4) : ℂ :=
  -Complex.I * ((t*ε*e i 0/2:ℝ):ℂ) * perturbPhi (reflected x)
def edge (ε t : ℝ) (x : Vec) (i : Fin 4) : U :=
  cayley (chargeEntry ε t x i) * diagonalU (t*edgeAngle x i)

theorem edge_SU (ε t : ℝ) (x : Vec) (i : Fin 4) : SU (edge ε t x i) :=
  SU_mul (cayley_SU _) (diagonalU_SU _)

theorem edge_zero (ε : ℝ) (x : Vec) (i : Fin 4) : edge ε 0 x i = 1 := by
  simp [edge,chargeEntry,diagonalU_zero,cayley_zero]

theorem reflected_step (x : Vec) (j : Fin 4) :
    reflected (x+e j) = if j=2 then reflected x-e j else reflected x+e j := by
  funext i
  fin_cases j <;> fin_cases i <;> simp [reflected,e,Pi.single_apply,sub_eq_add_neg,add_comm]

theorem reflected_phase (x : Vec) (j : Fin 4) :
    phaseTwice (twistAngle (axisWinding j) x) =
    if j=2 then (phase 1 2 j (reflected x))⁻¹ else phase 1 2 j (reflected x) := by
  fin_cases j <;> simp only [phaseTwice,twistAngle,theta,winding,axisWinding,reflected,
    phase,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Pi.single_apply,Fin.reduceFinMk,Fin.isValue,↓reduceIte, fourier_coe_apply]
  all_goals norm_num [← Complex.exp_neg,show (2:Fin 4) ≠ 0 by decide,
    show (2:Fin 4) ≠ 1 by decide,show (0:Fin 4) ≠ 2 by decide,show (0:Fin 4) ≠ 3 by decide,
    show (2:Fin 4) ≠ 3 by decide]
  all_goals congr 1; ring

theorem flux_phase (x : Vec) (j : Fin 4) :
    perturbPhi (reflected (x+e j)) =
      phaseTwice (twistAngle (axisWinding j) x)*perturbPhi (reflected x) := by
  rw [reflected_step,reflected_phase]
  split_ifs with h
  · subst j
    have a := NativeMagneticNeutralLift947.perturbPhi_seam 2 (reflected x-e 2)
    rw [sub_add_cancel] at a
    have eq : phase 1 2 2 (reflected x-e 2) = phase 1 2 2 (reflected x) := by
      simp [phase,e,Pi.single_apply]
    rw [eq] at a
    have nz : phase 1 2 2 (reflected x) ≠ 0 := norm_ne_zero_iff.mp
      ((MagneticPhysicalSeam947.phase_norm 1 2 2 (reflected x)).trans_ne one_ne_zero)
    rw [a,inv_mul_cancel_left₀ nz]
  · exact NativeMagneticNeutralLift947.perturbPhi_seam j (reflected x)

theorem diagonal_change (x : Vec) (i j : Fin 4) (t : ℝ) :
    t*edgeAngle (x+e j) i =
    twistAngle (axisWinding j) x + t*edgeAngle x i - twistAngle (axisWinding j) (x+t • e i) := by
  simp [edgeAngle,twistAngle,theta,reflected,winding,axisWinding,e,Pi.single_apply]
  split_ifs <;> ring

theorem edge_seam (ε t : ℝ) (x : Vec) (i j : Fin 4) :
    edge ε t (x+e j) i = diagonalU (twistAngle (axisWinding j) x) * edge ε t x i *
      (diagonalU (twistAngle (axisWinding j) (x+t • e i)))⁻¹ := by
  have h : chargeEntry ε t (x+e j) i =
      phaseTwice (twistAngle (axisWinding j) x)*chargeEntry ε t x i := by
    unfold chargeEntry
    rw [flux_phase]
    ring
  rw [edge,h,cayley_phase,diagonal_change,sub_eq_add_neg,diagonalU_add,diagonalU_add,
    ←diagonal_opposite,edge]
  group

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.edge_SU
#print axioms XuGap.MagneticGrid.edge_zero
#print axioms XuGap.MagneticGrid.reflected_step
#print axioms XuGap.MagneticGrid.reflected_phase
#print axioms XuGap.MagneticGrid.flux_phase
#print axioms XuGap.MagneticGrid.diagonal_change
#print axioms XuGap.MagneticGrid.edge_seam
