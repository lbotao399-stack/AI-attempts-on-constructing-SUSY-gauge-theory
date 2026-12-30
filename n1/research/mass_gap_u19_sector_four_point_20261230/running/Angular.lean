import LatticeGap.Nonfree
import SectorRunning.Target

/-! The fixed self-adjoint basis of the normalized limiting two-point kernel. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
open Complex
variable {r : ℝ}

def axis : Six → Fin 4 := ![0,0,0,1,2,3]

def signPhase (i : Fin 4) : ℂ := if i = 0 then 1 else I

def axial (u : E4) (i j : Fin 4) : ℂ :=
  signPhase i * signPhase j *
    (2 * (u i:ℂ) * (u j:ℂ) / (‖u‖:ℂ)^2 - (if i = j then 1 else 0))

def angular (u : E4) (p q : Six) : ℂ :=
  if p.val < 2 ∨ q.val < 2 then (if p = q then 1 else 0)
  else axial u (axis p) (axis q)

def model (u : E4) : Mat := Matrix.of fun p q => angular u p q / (‖u‖:ℂ)^6

theorem axial_time (i j : Fin 4) {t : ℝ} (ht : 0 < t) :
    axial (timePoint t) i j = if i = j then 1 else 0 := by
  simp only [axial,signPhase,timePoint,EuclideanSpace.single_apply,
    EuclideanSpace.norm_single,Real.norm_of_nonneg ht.le]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases h : i = j <;>
    simp_all [I_mul_I]
  field_simp [ofReal_ne_zero.mpr ht.ne']
  ring

theorem angular_time (p q : Six) {t : ℝ} (ht : 0 < t) :
    angular (timePoint t) p q = if p = q then 1 else 0 := by
  unfold angular
  split
  · rfl
  · rename_i h
    rw [axial_time _ _ ht]
    have he : axis p = axis q ↔ p = q := by
      fin_cases p <;> fin_cases q <;> simp [axis] at h ⊢
    simp only [he]

#print axioms SectorRunning.axis
#print axioms SectorRunning.signPhase
#print axioms SectorRunning.axial
#print axioms SectorRunning.angular
#print axioms SectorRunning.model
#print axioms SectorRunning.axial_time
#print axioms SectorRunning.angular_time

end SectorRunning
end
