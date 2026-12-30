import LatticeClient
import YM.CF.Matter.Mass

/-! Equality on each adjoint background under arbitrary link signs. The
fundamental weight, open transporters in the fundamental and the flux
periods are deliberately absent from this equality. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.Fock
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655
namespace Physical
variable {N : Side} {v : ℕ}

def flipLinks (U : Bkg N) (z : Edge (Site N) → Bool) : Bkg N :=
  fun a => if z a then central * U a else U a

theorem center_edge (U : Bkg N) (z : Edge (Site N) → Bool) (a : Edge (Site N)) :
    matter (flipLinks U z a) = matter (U a) := by
  unfold flipLinks
  split
  · rw [map_mul,central_matter,one_mul]
  · rfl

theorem center_walk (U : Bkg N) (z : Edge (Site N) → Bool) (x : Site N) (w : Walk) :
    matter (travel (flipLinks U z) x w) = matter (travel U x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [travel,travel,map_mul,map_mul,ih,Step.read,Step.read]
    split
    · rw [map_inv,map_inv,center_edge]
    · rw [center_edge]

theorem center_cap (U : Bkg N) (z : Edge (Site N) → Bool) (ε : ℝ) :
    PlaqBound matter (flipLinks U z) ε ↔ PlaqBound matter U ε := by
  simp only [PlaqBound,center_walk]

theorem center_operator (U : Bkg N) (z : Edge (Site N) → Bool) :
    (physicalFrame (flipLinks U z)).overlap = (physicalFrame U).overlap := by
  have h : (physicalFrame (flipLinks U z)).T = (physicalFrame U).T := by
    funext i
    change shift matter (flipLinks U z) (seams N) i = shift matter U (seams N) i
    unfold shift
    congr 1
    funext x
    simp only [hop,color,center_edge]
  have g : (physicalFrame (flipLinks U z)).gamma = (physicalFrame U).gamma := rfl
  have t : (physicalFrame (flipLinks U z)).chir = (physicalFrame U).chir := rfl
  simp only [WilsonFrame.overlap,WilsonFrame.H,WilsonFrame.H0,WilsonFrame.inc,
    WilsonFrame.lap,WilsonFrame.diff,h,g,t]

theorem center_mass (U : Bkg N) (z : Edge (Site N) → Bool) (e : Site N ≃ Fin v) (m : ℂ) :
    massMatrix e (flipLinks U z) m = massMatrix e U m := by
  rw [massMatrix,massMatrix,center_operator]
  rfl

/-- Every occupation coefficient agrees, including all singular cases,
when both background evaluations use the same port-basis source rows. -/
theorem center_wave (U : Bkg N) (z : Edge (Site N) → Bool) (e : Site N ≃ Fin v) (m : ℂ)
    (left : Bool) (rows : List (Model N → ℂ)) :
    inserted left (massMatrix e (flipLinks U z) m) (pullRows e rows) =
    inserted left (massMatrix e U m) (pullRows e rows) := by
  rw [center_mass]

theorem center_coefficients (U : Bkg N) (z : Edge (Site N) → Bool) (e : Site N ≃ Fin v)
    (left : Bool) (rows : List (Model N → ℂ)) (d : ℕ) :
    Majorana1655.numerator left (startMatrix e (flipLinks U z)) (endMatrix e (flipLinks U z))
      d (pullRows e rows) (ascending v) =
    Majorana1655.numerator left (startMatrix e U) (endMatrix e U)
      d (pullRows e rows) (ascending v) := by
  rw [startMatrix,startMatrix,center_operator]
  rfl

#print axioms YM.CF.SU.central_matter
#print axioms center_edge
#print axioms center_walk
#print axioms center_cap
#print axioms center_operator
#print axioms center_mass
#print axioms center_wave
#print axioms center_coefficients
end Physical
end Actual1655
