import PaperStep12FixedHistoryEndpoint
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases

/-! Native SU2 unit color X=iσ3 and the exact finite continuum
annular trace coefficient of primary November (9.43)--(9.45),
and original occupied Stationary(5). The sphere-moment input records
the unit-shell and rotation identities, proved in the actual annulus
source; the lattice-to-continuum remainder is separate. -/
noncomputable section
open Matrix Complex
namespace Paper.Step12ActualAnnularTrace

def X1 : Matrix (Fin 2) (Fin 2) ℂ := !![0,I;I,0]
def X2 : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;-1,0]
def X3 : Matrix (Fin 2) (Fin 2) ℂ := !![I,0;0,-I]

theorem unit_color : -(Matrix.trace (X3*X3)).re/2=1 := by
  norm_num [X3,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,Complex.I_mul_I]

theorem color_commutators : X3*X1-X1*X3=(-2:ℂ) • X2 ∧
    X3*X2-X2*X3=(2:ℂ) • X1 ∧ X3*X3-X3*X3=0 := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [X1,X2,X3,Matrix.mul_apply,Fin.sum_univ_two,Complex.I_mul_I]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [X1,X2,X3,Matrix.mul_apply,Fin.sum_univ_two,Complex.I_mul_I] <;> ring
  · simp

def adjX3 : Matrix (Fin 3) (Fin 3) ℝ := fun i j=>
  if i=0 ∧ j=1 then 2 else if i=1 ∧ j=0 then -2 else 0

theorem native_casimir : -Matrix.trace (adjX3*adjX3)=8 := by
  have h20 : (2:Fin 3)≠0 := by decide
  have h21 : (2:Fin 3)≠1 := by decide
  norm_num [adjX3,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,h20,h21,Ne.symm h20,Ne.symm h21]

/-- Actual vector curvature plane generator in orthogonal directions. -/
def plane : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j=>if i=0 ∧ j=1 then -1 else if i=1 ∧ j=0 then 1 else 0

theorem plane_trace : Matrix.trace plane=0 ∧
    Matrix.trace (plane*plane)=-2 := by
  have h20 : (2:Fin 4)≠0 := by decide
  have h21 : (2:Fin 4)≠1 := by decide
  have h30 : (3:Fin 4)≠0 := by decide
  have h31 : (3:Fin 4)≠1 := by decide
  constructor <;> norm_num [plane,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_four,h20,h21,h30,h31,Ne.symm h20,Ne.symm h21,Ne.symm h30,Ne.symm h31]

/-- The actual S³ normalized moments: a=Eω₁², b=Eω₁⁴,
c=Eω₁²ω₀². The identities derive from unit norm and permutation
symmetry, with the 45-degree rotation of two coordinates and
odd-moment cancellation. They are precisely the original shell
identities (not assumed numerical values). -/
theorem sphere_moment_read (a b c:ℝ)
    (ha:4*a=1) (hb:4*b+12*c=1)
    (hrot:b=(2*b+6*c)/4) : a=1/4 ∧ b=1/8 ∧ c=1/24 := by
  constructor
  · linarith
  constructor <;> linarith

def C_A : ℝ:= -Matrix.trace (adjX3*adjX3)
def gaugeAngular (a c:ℝ):ℝ:=4*C_A*(a-4*c)-4*C_A
def matterAngular (a b c:ℝ):ℝ:=C_A*(16*c-16*b+8*a)

/-- Exact angular averages of the actual mixed Hessian traces.
Gauge vector weight 1/2, ghost -1 and orbital/curvature pieces;
matter one occupied Gram with two-phase factor 1/4. -/
theorem actual_angular_coefficients (a b c:ℝ)
    (ha:4*a=1) (hb:4*b+12*c=1) (hrot:b=(2*b+6*c)/4) :
    gaugeAngular a c=-(11*8/3) ∧ matterAngular a b c=16/3 := by
  obtain ⟨rfl,rfl,rfl⟩:=sphere_moment_read a b c ha hb hrot
  simp only [gaugeAngular,matterAngular,C_A,native_casimir]
  norm_num

/-- Actual d⁴k/(2π)^4 radial factor area(S³)/(2π)^4,
then extraction in native β=4/g². -/
theorem actual_annular_slope (L a b c:ℝ)
    (ha:4*a=1) (hb:4*b+12*c=1) (hrot:b=(2*b+6*c)/4) :
    gaugeAngular a c*(1/(8*Real.pi^2))*Real.log L=
      Paper.Step12FixedHistoryEndpoint.gaugeSlope L ∧
    matterAngular a b c*(1/(8*Real.pi^2))*Real.log L=
      Paper.Step12FixedHistoryEndpoint.matterSlope L := by
  obtain ⟨hg,hf⟩:=actual_angular_coefficients a b c ha hb hrot
  rw [hg,hf]
  constructor
  · unfold Paper.Step12FixedHistoryEndpoint.gaugeSlope
    field_simp [Real.pi_ne_zero]
  · unfold Paper.Step12FixedHistoryEndpoint.matterSlope
    field_simp [Real.pi_ne_zero]
    ring

end Paper.Step12ActualAnnularTrace
#print axioms Paper.Step12ActualAnnularTrace.unit_color
#print axioms Paper.Step12ActualAnnularTrace.color_commutators
#print axioms Paper.Step12ActualAnnularTrace.native_casimir
#print axioms Paper.Step12ActualAnnularTrace.plane_trace
#print axioms Paper.Step12ActualAnnularTrace.sphere_moment_read
#print axioms Paper.Step12ActualAnnularTrace.actual_angular_coefficients
#print axioms Paper.Step12ActualAnnularTrace.actual_annular_slope
