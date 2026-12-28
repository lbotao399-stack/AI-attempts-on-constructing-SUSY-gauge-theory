import LocalBounds.SlotCharge
import LocalBounds.SlotDetect
import LocalBounds.ChiralAction
import LocalBounds.SlotVector
/-! Recover the charge action on fields up to equality on all compact
tests from the operator law and the actual multiplet identities. -/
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

theorem Compose.slot_left_test (M : PointMultiplet q.physical V τ)
    (z : Z) (f : τ) (p : Bool) (b : V) :
    M.smear f p (leftCharge M z b) =
      rotatedAction (rayOp q z).act (!p) (M.smear f (!p) b) := by
  change _ = rotatedAction (undottedCharge q.physical z) (!p) _
  cases p <;> simp [leftCharge,D1.mix,bar,M.hQ,undottedCharge,Superalgebra.undotted,
    rotatedAction,gradedAction_even,gradedAction_odd,add_mul,mul_add,smul_mul_assoc,
    mul_smul_comm] <;> module

theorem Compose.slot_right_test (M : PointMultiplet q.physical V τ)
    (z : Z) (f : τ) (p : Bool) (b : V) :
    M.smear f p (D1.barz M z b) =
      rotatedAction (rayOp q z).dagger.act (!p) (M.smear f (!p) b) := by
  rw [ray_dagger,←spin_charge]
  simp only [D1.barz,D1.mix,spinVariation,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,M.hbar]

theorem Compose.slot_left_mod (sample : sampleLabels M encode label)
    (cov : slotCovariant T M encode A) (law : dottedLaw q T)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (r : SL2) (z : Z) (b : V) :
    A r (leftCharge M z b) - leftCharge M (dottedImage r z) (A r b)
      ∈ compactKernel M encode := by
  apply slot_detect sample T unit mul strong motion (spinTranspose r)
  intro f p u v x y hx hy
  rw [map_sub,LinearMap.sub_apply,inner_sub_right,sub_eq_zero]
  rw [←spin_transpose_twice r,←cov (spinTranspose r) p _ f u v x y hx hy,
    spin_transpose_twice,slot_left_test,slot_left_test]
  exact slot_bracket cov unit mul strong motion
    (slot_q_intertwine law unit mul strong motion (spinTranspose r) z) f (!p) b u v x y hx hy

theorem Compose.slot_right_mod (sample : sampleLabels M encode label)
    (cov : slotCovariant T M encode A) (law : dottedLaw q T)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (r : SL2) (z : Z) (b : V) :
    A r (D1.barz M z b) - D1.barz M (dottedImage r z) (A r b)
      ∈ compactKernel M encode := by
  apply slot_detect sample T unit mul strong motion (spinTranspose r)
  intro f p u v x y hx hy
  rw [map_sub,LinearMap.sub_apply,inner_sub_right,sub_eq_zero]
  rw [←spin_transpose_twice r,←cov (spinTranspose r) p _ f u v x y hx hy,
    spin_transpose_twice,slot_right_test,slot_right_test]
  exact slot_bracket cov unit mul strong motion
    (slot_bar_intertwine law (spinTranspose r) z) f (!p) b u v x y hx hy

#print axioms XuGap.Compose.slot_left_test
#print axioms XuGap.Compose.slot_right_test
#print axioms XuGap.Compose.slot_left_mod
#print axioms XuGap.Compose.slot_right_mod
end XuGap
