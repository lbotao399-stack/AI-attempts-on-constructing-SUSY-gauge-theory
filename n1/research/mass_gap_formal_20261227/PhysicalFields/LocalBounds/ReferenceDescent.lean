import LocalBounds.AxisAction
/-! Construct the original collision descent from pre-collision tests.
All frame changes, weights, parities and differentiated translation
laws use one SL2 action. The local shell is read only through its
tested infinitesimal generator. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
open scoped Matrix MatrixGroups
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
variable {i : Λ} {x : V} {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

    {label : Bool → V → Λ} {a one : V} {L : Finset UniformGradient.Chart}
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {T : SL2 → H ≃ₗᵢ[ℂ] H}
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
variable {n : ℕ} {d₀ : Fin n → ℝ → ℂ} {X : Fin n → firstForm V}

variable {Ω E₀ E₁ I W U J : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {D₀ : AngularExpansion Ω E₀ E₁} {P : Separated I V} {S : DottedSpin V Z}
    {K : UnitGradient D₀ S P (Op H)} {fp : FinitePart}
    {R₀ : RotationFields V} {β : PointBoost R₀.q}
    {A' : RotationTests U} {φ : U →ₗ[ℂ] V →ₗ[ℂ] W}
    {shell : RotationShell R₀ A' φ J} {d : DottedFrame S z R₀.q}

variable {Φ : AngularWord P Unit} {Y : Z → Fin 2 → I → ℝ → ℂ}

theorem Compose.measured_scalar {b : V}
    (tested : ∀ j, fp.value (Φ.test () j) - v^2 * P.eval j one = P.eval j b) :
    Φ.part fp () - v^2 • one = b := by
  apply P.detects
  intro j
  rw [map_sub,map_smul,smul_eq_mul,← Φ.test_part]
  exact tested j

def Compose.referenceDescent (K : UnitGradient D₀ S P (Op H)) (fp : FinitePart)
    (c : chargeColumns M A) (poly : tensorOrbits A)
    (rot : pointRotations M (restrictSpin A)) (hz : direction z 0 = 1)
    (ref : referenceComponents M A S K.v)
    (err : meanRemainder P d₀ X Y) (law : ∀ j, firstTensor A (X j))
    (tested : ∀ j, fp.value (Φ.test () j) - v^2 * P.eval j one = P.eval j (S.q K.v))
    (target : S.target (S.q K.v) = S.q K.v)
    (stationary : ∀ i j, M.deriv i j one = 0)
    (sh : RotationShell (rotatedFields rot (axis_companion hz)) A' φ J)
    (cartan : shellAxis A sh)
    (Q : I → I) (L₀ : Fin 2 → I → I)
    (moveQ : ∀ j b, P.eval j (D1.barz M (perp z) b) = P.eval (Q j) b)
    (moveP : ∀ i j b, P.eval j (D1.pz M z i b) = P.eval (L₀ i j) b)
    (first : ∀ i j, Y z i (Q j) =ᶠ[atTop] Φ.test () (L₀ i j)) :
    CollisionDescent K fp (referenceFrame c ref hz) (rayColumn z) (fieldBoost c poly hz) sh where
  Φ := Φ
  U := meanWords err z
  one := one
  ξ := v^2
  scalar := measured_scalar tested
  target := by rw [measured_scalar tested,target]
  invariant := by rw [measured_scalar tested]; exact ref.2.1 _
  Q := Q
  L := L₀
  move_q := moveQ
  move_p := moveP
  descent := first
  constant i := by
    change D1.pz M z i one = 0
    simp only [D1.pz,D1.mix,LinearMap.add_apply,LinearMap.smul_apply,stationary,smul_zero,add_zero]
  t := leftHalf
  nonzero := left_half_nonzero
  spin_U i := by rw [mean_slot]; exact axis_first cartan (mean_tensor law fp) i _
  spin_Y i := axis_gradient c cartan i z (observed_frame c ref hz)
  weight_U := mean_rapidity err law fp hz
  odd_U := mean_parity err law fp z
  weight_Y := reference_lab c ref hz poly
  odd_Y := reference_parity c ref hz poly
  derivative := by
    rw [field_direction (rotated_slots rot (axis_companion hz))]
    exact lab_translation c hz
  even_p := by
    rw [field_direction (rotated_slots rot (axis_companion hz))]
    exact central_translation c z

#print axioms XuGap.Compose.measured_scalar
end XuGap
