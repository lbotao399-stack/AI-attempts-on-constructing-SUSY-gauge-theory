import CartanSplit
import ZRot

/-! The neutral charge is the free antiperiodic line for every Cartan field.
Comparison at zero angle excludes it without imposing flatness on the other lines. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux
variable {N : Side}

theorem line_neutral_free (φ : Edge (Site N) → ℝ) :
    lineFrame φ (0,2) = lineFrame (fun _ : Edge (Site N) => 0) (0,2) := by
  have e : lineLinks φ (0,2) = lineLinks (fun _ : Edge (Site N) => 0) (0,2) := by
    funext u
    apply Subtype.ext
    change cartanPhase (φ u) (0,2) • (1 : Op (Fin 1)) = cartanPhase 0 (0,2) • 1
    rw [cartanPhase_zero,cartanPhase_zero]
  rw [lineFrame,lineFrame,e]

theorem cartan_neutral (φ : Edge (Site N) → ℝ) :
    lineDim φ (0,2) = 0 := by
  let f := fun _ : Edge (Site N) => (0:ℝ)
  have free : (fun e => zrot (f e)) = (1 : Bkg N) := funext fun _ => zrot_zero
  have cap : PlaqBound matter (N:=N) (fun e => zrot (f e)) (1/60) := by
    rw [free]
    intro x i j _
    rw [square_product]
    simp
  have eq := cartan_total_dim f cap
  rw [free,free_dim] at eq
  have hz : lineDim f (0,2) = 0 := by omega
  rw [lineDim,line_neutral_free]
  exact hz

theorem cartan_nullity (φ : Edge (Site N) → ℝ)
    (cap : PlaqBound matter (N:=N) (fun e => zrot (φ e)) (1/60)) :
    kernelDim (N:=N) (fun e => zrot (φ e)) 0 =
      lineDim φ (0,0) + lineDim φ (0,1) := by
  rw [cartan_total_dim φ cap,cartan_neutral,add_zero]

#print axioms line_neutral_free
#print axioms cartan_neutral
#print axioms cartan_nullity
end Actual1655.EvenFlux
