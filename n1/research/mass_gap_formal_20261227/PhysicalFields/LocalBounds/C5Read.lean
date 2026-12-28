import LocalBounds.FourRead
import LocalBounds.EvenSource
import LocalBounds.HighSum

/-!
All six strict timelike tests for one actual probe. We use the
original spin action, the same cut in all six terms and the exact
labels, with the adjoint columns derived in the same construction.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c d : Λ}
    {g : Generators m} (q : Charges g F.grade)

local notation "lo" => 𝓝[>] (0:ℝ)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {ρ : ℝ} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}


variable {P : ℕ → Ops D} {M R : ℝ} {N : ℕ}

open UniformGradient Displace.Terms
variable {r : ℝ}


include unit mul strong motion in
theorem Compose.timelike_from_fields (loc : F.Local g q.positive t)
    (turn : ∀ k : SU2, turnsFamily F (T k.val)) (var : rawVariations F q)
    (law : dottedLaw q T) (hv : v ≠ 0) (p : Probe L) (ℓ : Fin 4 → Λ)
    {x : ℕ → ℝ → physicalSite q p.spinor p.w} (hx : siteComponents F ℓ v x)
    (ps : F.parity (ℓ 3) = F.parity (ℓ 0)) (pa : F.parity (ℓ 2) = F.parity (ℓ 1))
    (wt : ∀ i : Fin 8, i.val < 4 → ∀ r : ℝ, 1 ≤ r →
      wordBoost T (rayAxis p.spinor) 2 (siteWord v x x i r))
    {X Y : ℝ → H →L[ℂ] H} (h : wholeBounds s P M N)
    (hp : ∀ i, LinePoly F g q.positive (diamond 0 R) false (P i))
    (wp : wordBoost T (rayAxis p.spinor) 2 P) (hx₀ : X =ᶠ[lo] wordValue s P)
    (hy : highComponents T F Y) :
    timelikeSites (physicalProj m Spectral.timelike) hv p x x X Y := by
  intro ρ hρ
  exact ⟨even_source q T unit mul strong motion loc turn var law hv p hρ.1 h hp wp hx₀,
    high_components g q.positive T unit mul strong motion loc turn hy hv p ρ,
    four_read q T unit mul strong motion loc turn var law hv p hρ.1 ℓ hx ps pa wt⟩

#print axioms XuGap.Compose.timelike_from_fields
end XuGap
