import LocalBounds.QuotientAction
import LocalBounds.SlotLabels
import LocalBounds.FrameLabels
import LocalBounds.SlotColumns
/-! Projecting the multiplet need not change any of the four selected
physical labels. The site relations for those very labels will follow
from the rotation identities on the quotient. -/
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

theorem Compose.quotient_frame
    (stable : ∀ r : SL2, ∀ {b}, b ∈ compactKernel M encode →
      A r b ∈ compactKernel M encode)
    {hz : det z (perp z) = 1} (h : compactFields M (restrictSpin A) encode v ℓ hz w) :
    compactFields (F:=F) (compactMultiplet M encode)
      (restrictSpin (quotientSpin A (compactKernel M encode) stable)) compactProbe v ℓ hz w := by
  intro f
  simp only [scalarTest,offsetTest,compact_probe_eq]
  exact h f

theorem Compose.quotient_vacuum (hv : scalarVacuum M encode v) :
    scalarVacuum (compactMultiplet M encode) compactProbe v := by
  obtain ⟨f,mass,eq⟩ := hv
  refine ⟨f,mass,?_⟩
  rw [compact_probe_eq]
  exact eq

theorem Compose.quotient_rotations (h : sampleLabels M encode label)
    (cov : slotCovariant T M encode A) (law : dottedLaw q T)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (vector : ∀ r i j, A r (M.J i j) =
      D1.mix (matrixColumn r i) (D1.jz M (bar (matrixColumn r j))))
    (stable : ∀ r : SL2, ∀ {b}, b ∈ compactKernel M encode →
      A r b ∈ compactKernel M encode) :
    pointRotations (compactMultiplet M encode)
      (restrictSpin (quotientSpin A (compactKernel M encode) stable)) := by
  have vc := quotient_covariant stable cov
  have h' := quotient_samples h
  have sep := compact_separates M encode
  exact spin_action_rotations (quotient_current stable vector)
    (slot_left h' vc law unit mul strong motion sep)
    (slot_right h' vc law unit mul strong motion sep)

#print axioms XuGap.Compose.quotient_frame
#print axioms XuGap.Compose.quotient_vacuum
#print axioms XuGap.Compose.quotient_rotations
end XuGap
