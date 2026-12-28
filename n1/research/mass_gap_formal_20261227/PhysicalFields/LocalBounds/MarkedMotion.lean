import LocalBounds.LiftedAngle
import LocalBounds.MarkedAngular
import LocalBounds.MarkedFit
import LocalBounds.ReferenceLines
/-! The marked primitive has a fixed compact weight. Its central
character is the same weight at 2π. Assemble the actual displaced
reading with the common two-column input. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V I : Type} [AddCommGroup V] [Module ℂ V] {P : Separated I V}
    {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {z : Z} {poly : tensorOrbits A} {hz : direction z 0 = 1}

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {T S H : I → ℝ → ℂ} {p q : Module.End ℂ V} {J Q : I → I}

theorem Compose.marked_weight {W : AngularWord P Unit} (e : W.test () = H)
    (a : angleTest P H poly hz) (k : Fin W.n) (b r : ℂ) :
    complexLab poly hz r ((markedWord W).field b k) =
      Complex.exp (r * 2) • (markedWord W).field b k := by
  change complexLab poly hz r (b • reduceFields W.c (W.field ()) k) =
    Complex.exp (r * 2) • b • reduceFields W.c (W.field ()) k
  rw [map_smul,column_angle a e,smul_comm]

theorem Compose.marked_motion {N : AngularWord P (ℂ × Z)}
    (n : N.test = spinAt (markedMode T) (markedMode S))
    (a : localFit P T) (b : localFit P S) (c : localFit P H)
    (hp : ∀ j x, P.eval j (p x) = P.eval (J j) x)
    (hq : ∀ j x, P.eval j (q x) = P.eval (Q j) x)
    (angle : angleTest P H poly hz) :
    ∃ G : AngularMotion markedAngular N z p q,
      G.U.test (markedAngular.ev 1) = displacementRead T S H z J Q ∧ fieldStabilizer A G 1 := by
  obtain ⟨Y,u⟩ := fitted_scalar (displacement_fit a b c hp hq z)
  obtain ⟨W,e⟩ := fitted_scalar c
  have move (r : ℂ) (j : I) : (markedWord Y).test (markedAngular.d r) j =ᶠ[atTop]
      N.test (r,z) (J j) + (markedWord W).test r (Q j) := by
    refine Eventually.of_forall fun t => ?_
    change r * Y.test () j t = N.test (r,z) (J j) t + r * W.test () (Q j) t
    rw [n,e,u]
    simp only [displacementRead,spinAt,marked_mode]
    ring
  let G : AngularMotion markedAngular N z p q := ⟨markedWord Y,markedWord W,J,Q,hp,hq,move⟩
  refine ⟨G,?_,?_,?_⟩
  · rw [marked_one]
    exact marked_value u
  · intro v k
    change A spinCenter ((markedWord W).field v k) = _
    rw [← complex_lab_center poly hz,marked_weight e angle,angle_two,one_smul]
  intro t
  refine ⟨LinearMap.id,LinearMap.id,LinearMap.id,fun _ => rfl,?_,rfl,?_⟩
  · intro r
    exact congrArg markedAngular.d (unitary_adjoint (LinearIsometryEquiv.refl ℂ ℂ) r)
  intro v k
  have w := marked_weight e angle k v t
  rw [complex_lab_real,← Complex.ofReal_ofNat 2,← Complex.ofReal_mul,← Complex.ofReal_exp] at w
  exact w

#print axioms XuGap.Compose.marked_weight
#print axioms XuGap.Compose.marked_motion
end XuGap
