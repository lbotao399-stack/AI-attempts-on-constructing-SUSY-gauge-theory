import CartanColor

/-! Scalar Wilson frames on the three Cartan eigenspaces.
Each uses the original four spin seams, including the neutral frame. -/
set_option autoImplicit false
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

abbrev LineSite (N : Side) := Tx N (Fin 1)

def lineLink (s : ℝ) (c : Slot) : UNI (Fin 1) :=
  ⟨cartanPhase s c • (1 : Op (Fin 1)),by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [star_smul,star_one,Matrix.smul_mul,Matrix.one_mul,smul_smul,cartan_unit,one_smul]⟩

def lineLinks (φ : Edge (Site N) → ℝ) (c : Slot) : RLink N (UNI (Fin 1)) :=
  fun e => lineLink (φ e) c

def lineFrame (φ : Edge (Site N) → ℝ) (c : Slot) : WilsonFrame (LineSite N) :=
  frame (MonoidHom.id (UNI (Fin 1))) (lineLinks φ c) (anticut N)

def lineDim (φ : Edge (Site N) → ℝ) (c : Slot) :=
  Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (lineFrame φ c).overlap))

#print axioms lineFrame
#print axioms lineDim
end Actual1655.EvenFlux
