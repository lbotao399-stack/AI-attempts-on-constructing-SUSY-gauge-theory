import LocalBounds.RegularFrames
import LocalBounds.CurrentLabels
/-! The normalized index involution leaves the measured site relations,
finite expansion requests and positive-band readings unchanged. -/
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

theorem Compose.real_requests {l : Z → Momentum → Fin 4 → Λ} {v ξ : ℂ} {P : Prop}
    (request : measuredRequests (F:=realFamily F) (q:=q) T l v ξ P) :
    measuredRequests (F:=F) (q:=q) T l v ξ P := request

theorem Compose.real_samples (h : sampleLabels M encode label) :
    sampleLabels (F:=realFamily F) (q:=q) M encode label := h

theorem Compose.real_reading (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) :
    readFromTests (samples_physical (F:=realFamily F) (q:=q)
      (real_local (q:=q) loc) (real_samples h)) =
    readFromTests (samples_physical loc h) := by
  funext e
  apply LinearMap.ext
  intro x
  by_cases he : 0 < e
  · exact entry_unique
      (read_entry (samples_physical (F:=realFamily F) (q:=q)
        (real_local (q:=q) loc) (real_samples h)) he x)
      (read_entry (samples_physical loc h) he x)
  · simp only [readFromTests,dif_neg he]

theorem Compose.real_variations (h : smearVariations F q) : smearVariations (realFamily F) q := h

theorem Compose.real_turns {k : SL2} {U : H ≃ₗᵢ[ℂ] H} (h : smearTurns F q k U) :
    smearTurns (realFamily F) q k U := h

#print axioms XuGap.Compose.real_requests
#print axioms XuGap.Compose.real_samples
#print axioms XuGap.Compose.real_reading
#print axioms XuGap.Compose.real_variations
#print axioms XuGap.Compose.real_turns
end XuGap
