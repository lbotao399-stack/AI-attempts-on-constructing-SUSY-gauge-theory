import LocalBounds.SlotSmear
import LocalBounds.SlotDense
/-! Equality on compact tests. This relation can also be used if the
abstract test space has vectors invisible to all physical observations. -/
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

def Compose.compactKernel (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ) :
    Submodule ℂ V where
  carrier := {b | ∀ f : hookTests.compact, ∀ p, M.smear (encode f) p b = 0}
  zero_mem' _ _ := map_zero _
  add_mem' ha hb f p := by rw [map_add,ha f p,hb f p,add_zero]
  smul_mem' z b hb f p := by rw [map_smul,hb f p,smul_zero]

theorem Compose.compact_iff (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (b c : V) : b - c ∈ compactKernel M encode ↔
      ∀ f : hookTests.compact, ∀ p, M.smear (encode f) p b = M.smear (encode f) p c := by
  change (∀ f : hookTests.compact, ∀ p, M.smear (encode f) p (b-c) = 0) ↔ _
  simp only [map_sub,sub_eq_zero]

theorem Compose.slot_detect (sample : sampleLabels M encode label)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (r : SL2) (b : V)
    (e : ∀ (f : hookTests.compact) p (u v x y : D), T r u = (x:H) → T r v = (y:H) →
      ⟪u,M.smear (encode f) p b v⟫_ℂ = 0) : b ∈ compactKernel M encode := by
  intro f p
  rw [←(sample p b).2 f]
  apply paired_zero q T unit mul strong motion r
  intro u v x y hx hy
  rw [(sample p b).2 f]
  exact e f p u v x y hx hy

theorem Compose.slot_invariant (sample : sampleLabels M encode label)
    (cov : slotCovariant T M encode A)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (r : SL2) {b : V} (hb : b ∈ compactKernel M encode) :
    A r b ∈ compactKernel M encode := by
  apply slot_detect sample T unit mul strong motion (spinTranspose r)
  intro f p u v x y hx hy
  have eq := cov (spinTranspose r) p b f u v x y hx hy
  have e := hb (spinCompactTest (spinTranspose r) f) p
  change M.smear (encode (spinTestFunction (spinTranspose r) f)) p b = 0 at e
  rw [spin_transpose_twice,e,LinearMap.zero_apply,inner_zero_right] at eq
  exact eq.symm

#print axioms XuGap.Compose.compact_iff
#print axioms XuGap.Compose.slot_detect
#print axioms XuGap.Compose.slot_invariant
end XuGap
