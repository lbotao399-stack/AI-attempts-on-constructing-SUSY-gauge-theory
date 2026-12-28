import LocalBounds.FlipOrbit
import LocalBounds.ReferenceDescent
/-! The left Cartan rotation in the shell Ward identity acts on
the original point field space. The complex-axis parameter uses
one half of the Cartan generator. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {z : Z} {t : ℝ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {x y : V} {r : SL2} {P Q : ℂ → SL2} {X Y : Mat2}

theorem Compose.flip_h (u : ℂ) : flipSpin (curveH u) = curveH (conj u) := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change dottedMatrix (curveH u) i j = (curveH (conj u):Mat2) i j
  fin_cases i <;> fin_cases j <;>
    simp [dottedMatrix,curveH,complexAxis,← Complex.exp_conj]

theorem Compose.jet_left_part {f : ℂ → ℂ} {a b : ℂ} (h : complexJet f a b) :
    leftPart f = a := by
  have r := (h 1).deriv
  simp only [one_mul,map_one] at r
  rw [leftPart,r,(h Complex.I).deriv,Complex.conj_I]
  linear_combination (b-a)/2 * Complex.I_mul_I

def Compose.shellCartan (poly : tensorOrbits A) : Module.End ℂ V :=
  (1/2:ℂ) • rightH (flip_orbit poly)

theorem Compose.shell_cartan (poly : tensorOrbits A) (x : V) (l : V →ₗ[ℂ] ℂ) :
    l (shellCartan poly x) = leftPart (fun u => l (A (complexAxis u) x)) := by
  have jet : complexJet (fun u => l (A (complexAxis u) x))
      (l (shellCartan poly x)) ((1/2:ℂ) * l (rightH poly x)) := by
    intro r
    have d := orbit_columns poly curve_h_tangent flip_h x l (r/2)
    have e (t : ℝ) : curveH (r/2*t) = complexAxis (r*t) := by unfold curveH; congr 1; ring
    simp only [e,map_div₀,map_ofNat] at d
    simp only [shellCartan,LinearMap.smul_apply,map_smul,smul_eq_mul,rightH]
    convert d using 1
    ring
  exact (jet_left_part jet).symm

theorem Compose.center_column (c : tensorOrbits A) (x : V) :
    A spinCenter (shellCartan c x) = shellCartan c (A spinCenter x) := by
  have e := rotate_h (flip_orbit c) (flipSpin spinCenter) x
  simp [flip_entry,flip_action,spinCenter] at e
  rw [shellCartan,LinearMap.smul_apply,map_smul,LinearMap.smul_apply,spinCenter,e]

#print axioms XuGap.Compose.flip_h
#print axioms XuGap.Compose.jet_left_part
#print axioms XuGap.Compose.shell_cartan
#print axioms XuGap.Compose.center_column
end XuGap
