import LocalBounds.LaboratoryLines
import LocalBounds.RealRequests
/-! Replacing the dual label map does not change the sampled
short-distance data. The extracted read map is transported by
its tested uniqueness on positive bands. -/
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
variable {n : Spatial} {j : ℝ} {p : Bool}


theorem Compose.real_laboratory (lines : laboratoryLines M A label a one v read) :
    laboratoryLines (F:=realFamily F) (q:=q) M A label a one v read := lines

theorem Compose.real_laboratory_read (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label)
    (lines : laboratoryLines M A label a one v (readFromTests (samples_physical loc h))) :
    laboratoryLines (F:=realFamily F) (q:=q) M A label a one v
      (readFromTests (samples_physical (F:=realFamily F) (q:=q)
        (real_local (q:=q) loc) (real_samples h))) := by
  rw [real_reading (F:=F) (q:=q) loc h]
  exact real_laboratory (F:=F) (q:=q) lines

#print axioms XuGap.Compose.real_laboratory
#print axioms XuGap.Compose.real_laboratory_read
end XuGap
