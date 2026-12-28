import LocalBounds.InwardLocal
import LocalBounds.RawLabels
import LocalBounds.LocalIntegration

/-!
# The complete even primitive

Add the finite sum of point labels at the origin to the integrated
signed separation product. The inputs concern the unintegrated fields,
the actual point forms, and the norm of the physical evaluation map.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c : Λ}
    {g : Generators m} (q : Charges g F.grade)

local notation "lo" => 𝓝[>] (0:ℝ)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}

open UniformGradient Displace.Terms
variable {r e : ℝ} {ℓ : Fin 4 → Λ}
local notation "OpH" => H →L[ℂ] H

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [CompleteSpace E]

def Compose.pointExpansion (T : SL2 → H ≃ₗᵢ[ℂ] H) (F : PointFamily m Λ)
    (n : Spatial) (j : ℝ) (X : ℝ → OpH) : Prop :=
  ∃ (k : ℕ) (l : Fin k → Λ) (z : Fin k → ℂ), (∀ i, F.parity (l i) = false) ∧
    labelWeight T F n j l z ∧ ∀ e, 0 < e → X e = labelBlock F l z e

include unit mul strong motion in
theorem Compose.primitive_local (loc : F.Local g q.positive t) (p : Probe L)
    {x : ℕ → ℝ → physicalSite q p.spinor p.w} (hx : siteComponents F ℓ v x)
    (hb : F.parity (ℓ 3) = false)
    (ps : F.parity (ℓ 3) = F.parity (ℓ 0)) (pa : F.parity (ℓ 2) = F.parity (ℓ 1))
    (wt : siteWeights T F p ℓ)
    (cut : ℝ → E →L[ℂ] OpH)
    (bnd : ∃ (K : ℝ) (u : ℕ), 0 ≤ K ∧ ∀ e, 0 < e → ‖cut e‖ ≤ K * (1+e)^u)
    (fp : FinitePart) (A : WilsonWord E) (Y : E)
    (pt : pointExpansion T F (rayAxis p.spinor) 2 (fun e => cut e Y))
    (raw : ∀ e, 0 < e → ∀ t, 0 ≤ t → cut e (A.field t) = inwardM x e t) :
    ∃ d : ℕ, (fun e => cut e (Y + A.integrated fp)) ∈
      localLimits g q.positive F T (rayAxis p.spinor) 2 2 d := by
  obtain ⟨k,l,z,hpar,hw,eq⟩ := pt
  obtain ⟨d₀,hD⟩ := labels_local g q.positive T unit mul strong motion p hpar hw eq
  obtain ⟨K,u,hK,cost⟩ := bnd
  obtain ⟨d,h⟩ := inward_local q T unit mul strong motion loc p hx hb ps pa wt
  have hwil := wilson_local g q.positive T unit mul strong motion (probe_axis p) cut hK cost
    fp A (fun t ht => local_limits_eq g q.positive T (h t ht) fun e he => (raw e he t ht).symm)
  let N := localLimits g q.positive F T (rayAxis p.spinor) 2 2 (max d₀ (max (d+1) u))
  have both := N.add_mem (local_limits_mono g q.positive T hD (le_max_left _ _))
    (local_limits_mono g q.positive T hwil (le_max_right _ _))
  exact ⟨_,local_limits_eq g q.positive T both fun e _ => (map_add (cut e) Y (A.integrated fp)).symm⟩

#print axioms XuGap.Compose.primitive_local
end XuGap
