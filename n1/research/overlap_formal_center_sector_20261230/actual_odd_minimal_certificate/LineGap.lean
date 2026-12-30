import SpinGap
import SparseClient

/-! The actual line Laplacian is the scalar signed hopping sum
tensored with the spin and singleton identities. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

def siteHop (φ : Edge (Site N) → ℝ) (c : Slot) (i : Axis) : Op (Site N) :=
  Matrix.of fun x y => if x + step i = y then
    seam (anticut N) x i * cartanPhase (φ (x,i)) c else 0

def siteLap (φ : Edge (Site N) → ℝ) (c : Slot) : Op (Site N) :=
  ∑ i, (1 - (1/2:ℝ) • (siteHop φ c i + star (siteHop φ c i)))

theorem line_site_hop (φ : Edge (Site N) → ℝ) (c : Slot) (i : Axis) :
    (lineFrame φ c).T i = siteHop φ c i ⊗ₖ (1:Op ScalarSpin) := by
  change shift (MonoidHom.id (UNI (Fin 1))) (lineLinks φ c) (anticut N) i = _
  ext ⟨x,a⟩ ⟨y,b⟩
  simp only [shift,jump_apply,hop,color,MonoidHom.id_apply,lineLinks,lineLink,op_kron_smul,
    Matrix.one_kronecker_one,mul_assoc,advance,Equiv.coe_fn_mk,Matrix.smul_apply,
    smul_eq_mul,Matrix.kronecker_apply,siteHop,Matrix.of_apply,ite_mul,zero_mul]

theorem line_site_lap (φ : Edge (Site N) → ℝ) (c : Slot) :
    scalarLap (lineFrame φ c) = siteLap φ c ⊗ₖ (1:Op ScalarSpin) := by
  rw [scalarLap,← scalarLap_formula,siteLap,Fin.sum_univ_four,Fin.sum_univ_four]
  simp only [WilsonFrame.lap,line_site_hop,op_star_kron,star_one,Matrix.add_kronecker,
    gap_sub_left,Matrix.smul_kronecker,Matrix.one_kronecker_one]

theorem line_scalar_test (φ : Edge (Site N) → ℝ) (c : Slot) (g : Site N → ℂ)
    (lo : (156/10000:ℝ) • (1:Op (Site N)) ≤ siteLap φ c)
    (hi : (306/10000:ℝ) • (1:Op (Site N)) -
      (15/1000:ℝ) • Matrix.vecMulVec g (star g) ≤ siteLap φ c) :
    ScalarTest (lineFrame φ c) (spinGround g) := by
  intro w hw
  rw [line_site_lap,line_selector]
  exact spin_gap (siteLap φ c) g lo hi w hw

#print axioms line_site_hop
#print axioms line_site_lap
#print axioms line_scalar_test
end Actual1655.EvenFlux
