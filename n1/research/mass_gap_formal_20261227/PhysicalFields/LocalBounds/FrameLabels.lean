import LocalBounds.ScalarLabel
import LocalBounds.ParityRows
/-! The four elementary site fields now share a fixed label map.
In each unit frame the primitive uses the actual rotated B* field. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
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

open Classical in
def Compose.chosenTurn (z : Z) : SU2 :=
  if hz : det z (perp z) = 1 then spinTurn z hz else 1

def Compose.frameLabels (M : PointMultiplet q.physical V τ)
    (label : Bool → V → Λ) (a one : V) (R : SU2 →* (V ≃ₗ[ℂ] V))
    (v : ℂ) (z : Z) (w : Momentum) : Fin 4 → Λ :=
  ![label false (a - v • one), label true (diag (odd M) z),
    label true (offsetVector M z (coordinates w)),
    label false (samplePrimitive M (R (chosenTurn z) M.Bstar) z (coordinates w))]

theorem Compose.frame_parities (h : sampleLabels M encode label)
    (a one : V) (R : SU2 →* (V ≃ₗ[ℂ] V)) (v : ℂ) (z : Z) (w : Momentum) :
    let l := frameLabels M label a one R v z w
    F.parity (l 3) = false ∧ F.parity (l 0) = false ∧
      F.parity (l 1) = true ∧ F.parity (l 2) = true :=
  ⟨(h false _).1,(h false _).1,(h true _).1,(h true _).1⟩

theorem Compose.frame_samples (h : sampleLabels M encode label) (ha : scalarSample M encode a)
    (ho : unitSample M encode one) (R : SU2 →* (V ≃ₗ[ℂ] V)) (v : ℂ)
    (hz : det z (perp z) = 1) (w : Momentum) :
    compactFields M R encode v (frameLabels M label a one R v z w) hz w := by
  intro f
  refine ⟨sample_center h ha ho v f,?_,?_,?_⟩
  · refine ((h true (diag (odd M) z)).2 f).trans ?_
    rw [← null_tested M (encode f) z,D1.tested,null_odd M z (encode f),zero_add]
  · refine ((h true (offsetVector M z (coordinates w))).2 f).trans ?_
    rw [offsetTest,← offset_tested M (encode f) z,D1.tested,offset_odd M z _ (encode f),zero_add]
  · refine ((h false (samplePrimitive M (R (chosenTurn z) M.Bstar) z (coordinates w))).2 f).trans ?_
    rw [chosenTurn,dif_pos hz,sample_primitive]

#print axioms XuGap.Compose.frame_parities
#print axioms XuGap.Compose.frame_samples
end XuGap
