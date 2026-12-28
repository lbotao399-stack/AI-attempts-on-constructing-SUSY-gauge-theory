import LocalBounds.SlotVector
import LocalBounds.SlotSmear
import LocalBounds.SlotDense
/-! Evenness of the whole orbit of the extreme component follows
from evenness at the base, read on the same field labels. -/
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

theorem Compose.slot_even (sample : sampleLabels M encode label)
    (cov : slotCovariant T M encode A)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (r : SL2) (f : hookTests.compact) :
    M.smear (encode f) true (A r M.Bstar) = 0 := by
  rw [←(sample true _).2 f]
  apply paired_zero q T unit mul strong motion (spinTranspose r)
  intro u v x y hx hy
  have eq := cov (spinTranspose r) true M.Bstar f u v x y hx hy
  rw [spin_transpose_twice,M.hEven,LinearMap.zero_apply,inner_zero_right] at eq
  rw [(sample true _).2 f]
  exact eq.symm

theorem Compose.slot_primitive (sample : sampleLabels M encode label)
    (cov : slotCovariant T M encode A)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (base : B (fourDotted (1,0)) = M.Bstar)
    (quartic : ∀ h z, A h (B (fourDotted z)) = B (fourDotted (dottedImage h z))) :
    primitiveTensor M (restrictSpin A) encode B :=
  primitive_from_rotations (slot_quartic base quartic)
    (fun r => slot_even sample cov unit mul strong motion r.val)

#print axioms XuGap.Compose.slot_even
#print axioms XuGap.Compose.slot_primitive
end XuGap
