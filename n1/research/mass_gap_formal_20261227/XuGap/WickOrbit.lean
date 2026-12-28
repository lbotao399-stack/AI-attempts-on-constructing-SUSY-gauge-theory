import XuGap.FrameMatrix
import XuGap.LongPosition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Entire Cartesian continuation of the position matrix

The off-diagonal time and space entries both carry minus i times
the sine. With this convention the imaginary angle gives the dual
of the physical momentum action.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}
variable {R : PointLorentz C B} (r : RestAxes B u)

def RestAxes.orbit (z : ℂ) (j k : Fin 4) : ℂ :=
  euclidAxis k j +
    ((Complex.cos z-1)*euclidAxis k 0 + (-Complex.I*Complex.sin z)*r.dir k)*euclidAxis j 0 +
    ((-Complex.I*Complex.sin z)*euclidAxis k 0 + (Complex.cos z-1)*r.dir k)*r.dir j

theorem RestAxes.orbit_entire (j k : Fin 4) : Differentiable ℂ (fun z => r.orbit z j k) := by
  unfold orbit
  fun_prop

theorem imaginary_sine (t : ℝ) :
    -Complex.I * Complex.sin (t*Complex.I) = (Real.sinh t : ℂ) := by
  rw [Complex.sin_mul_I,Complex.ofReal_sinh]
  ring_nf
  simp [Complex.I_sq]

theorem RestAxes.orbit_boost (t : ℝ) :
    r.orbit (t * Complex.I) = Z.action.positionEntry (r.returnBoost t) := by
  funext j k
  rw [LorentzAction.positionEntry,r.frame_read (r.return_position _ _),orbit,
    Complex.cos_mul_I, imaginary_sine]
  push_cast
  rfl

#print axioms XuGap.RestAxes.orbit_entire
#print axioms XuGap.imaginary_sine
#print axioms XuGap.RestAxes.orbit_boost

end XuGap
