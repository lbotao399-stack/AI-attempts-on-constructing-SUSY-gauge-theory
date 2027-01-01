import Su2Construction.Definitions
import XuGap.ActualU2APShiftPower

/-! The external binary two-form belongs to the probe, not to the choice of
physical vacuum. Only undivided integrals are used for nontrivial backgrounds. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1GaugeAdmissionU01 ActualU1WilsonFrameU01 ActualU2APShiftPower

variable {n : ℕ} [NeZero n]

def centerElement (b : ZMod 2) : SU2 :=
  if b = 0 then 1 else
    ⟨⟨(-1:Mat2), by
      rw [Matrix.mem_unitaryGroup_iff]
      simp⟩, by
      change (-1:Mat2).det = 1
      simp [Matrix.det_fin_two]⟩

def centerLift (η : Link n → ZMod 2) : Config n :=
  fun l => centerElement (η l)

def coboundary (η : Link n → ZMod 2) (x : Site n) (μ ν : Fin 4) : ZMod 2 :=
  η (x,μ) + η (advance x μ,ν) - η (advance x ν,μ) - η (x,ν)

def closedBackground (B : Site n → Fin 4 → Fin 4 → ZMod 2) : Prop :=
  (∀ x μ, B x μ μ = 0) ∧
  (∀ x μ ν, B x μ ν = -B x ν μ) ∧
  ∀ x μ ν ρ, B (advance x μ) ν ρ - B x ν ρ -
    (B (advance x ν) μ ρ - B x μ ρ) + (B (advance x ρ) μ ν - B x μ ν) = 0

def period (B : Site n → Fin 4 → Fin 4 → ZMod 2) (x : Site n) (μ ν : Fin 4) : ZMod 2 :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    B (((advancePerm μ)^i) (((advancePerm ν)^j) x)) μ ν

def fluxParity (B : Site n → Fin 4 → Fin 4 → ZMod 2) (x : Site n) : ZMod 2 :=
  period B x 0 1 * period B x 2 3 - period B x 0 2 * period B x 1 3 +
    period B x 0 3 * period B x 1 2

def corrected (B : Site n → Fin 4 → Fin 4 → ZMod 2) (U : Config n)
    (x : Site n) (μ ν : Fin 4) : Mat2 :=
  fundamental (centerElement (B x μ ν)) * plaquette U x μ ν

def backgroundWeight (β : ℝ) (B : Site n → Fin 4 → Fin 4 → ZMod 2) (U : Config n) : ℝ :=
  ∏ x : Site n, ∏ μ : Fin 4, ∏ ν : Fin 4,
    if μ < ν then plaquetteWeight β (corrected B U x μ ν) else 1

def backgroundSource (β m : ℝ) (B : Site n → Fin 4 → Fin 4 → ZMod 2)
    {k : ℕ} (f : Config n → Fin k → Slot n → ℂ) (c : Config n → ℂ) : ℂ :=
  ∫ U, c U * ((backgroundWeight β B U : ℂ) * fieldWord U m k (f U)) ∂linkMeasure n

def sheet (n : ℕ) (p : Fin 4 → Fin 4 → ZMod 2) (x : Site n) (μ ν : Fin 4) : ZMod 2 :=
  if (coord x μ).val + 1 = n ∧ (coord x ν).val + 1 = n then p μ ν else 0

abbrev Plane := {ij : Fin 4 × Fin 4 // ij.1 < ij.2}

def alternatingPeriods (p : Plane → ZMod 2) (μ ν : Fin 4) : ZMod 2 :=
  if h : μ < ν then p ⟨(μ,ν),h⟩ else if k : ν < μ then -p ⟨(ν,μ),k⟩ else 0

def sixPeriods (B : Site n → Fin 4 → Fin 4 → ZMod 2) (i : Plane) : ZMod 2 :=
  period B 0 i.val.1 i.val.2

end XuGap.Su2Construction
end
