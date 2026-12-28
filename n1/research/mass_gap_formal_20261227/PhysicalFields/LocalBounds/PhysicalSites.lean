import LocalBounds.CommonSeed
import LocalBounds.SiteRequests

/-!
# From compact point fields to the two ends of a separated product

The same site is evaluated on the two opposite arms. The only input
to the unfiltered start is the collision identity. The two endpoint
equalities, weak derivatives, all regularization statements, and the
common linear axes are consequences.
-/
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
local notation "OpH" => H →L[ℂ] H
local notation "lo" => 𝓝[>] (0:ℝ)
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {L : Finset UniformGradient.Chart} {p : Probe L}
    {K : Momentum → ℝ → Z →ₗ[ℂ] Op H} {X Y : ℝ → Op H}
    {x : ℕ → ℝ → physicalSite q p.spinor p.w}
    {T : Op H} {result : Prop}

def Compose.startIdentity (v : ℂ) (p : Probe L)
    (x : ℕ → ℝ → physicalSite q p.spinor p.w)
    (K : Momentum → ℝ → Z →ₗ[ℂ] Op H) (X Y : ℝ → Op H) : Prop :=
  ∀ᶠ e : ℝ in lo, ∀ he : e ∈ Ioc (0:ℝ) 1,
    startWord v x x e =
      partialSum g he.1.le (rayWeights p.spinor) (K p.w e p.spinor) +
      dotted q he.1.le (dottedWeights p.spinor) (X e) +
      partialSum g he.1.le (rayWeights p.spinor) (Y e)

def Compose.transferBounds (hv : v ≠ 0) (p : Probe L)
    (x : ℕ → ℝ → physicalSite q p.spinor p.w) (X Y : ℝ → Op H) : Prop :=
  ∃ A : ℝ,
    (∀ ρ ∈ Ioc (0:ℝ) 1,
      (testSix m (inverseAt hv p ρ) (limitSix (separatedSix v x x))).Even ρ A ∧
      (testSix m (inverseAt hv p ρ) (limitSix (separatedSix v x x))).Odd ρ A) ∧
    ∀ᶠ e : ℝ in lo, ∀ ρ ∈ Ioc (0:ℝ) 1,
      ‖operatorTest m e (inverseAt hv p ρ e) (X e)‖ ≤ A * e^3 * √ρ ∧
      ‖operatorTest m e (inverseAt hv p ρ e) (Y e)‖ ≤ A * (e^2 * √e) * (ρ * √ρ)

theorem Compose.fields_at_probe (loc : F.Local g q.positive hookTests)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    (rot : pointRotations M R) (hv : v ≠ 0) (p : Probe L)
    (h : compactFields M R encode v ℓ (companion p) p.w)
    (hi : startIdentity v p (compactSite rot h) K X Y)
    (ht : transferBounds hv p (compactSite rot h) X Y) :
    atSites (Op H) s.pieces M (positive read) hv
      (fieldSeed M encode v) (fieldSeed M encode v) K p
      (compactSite rot h) (compactSite rot h) X Y := by
  obtain ⟨weak,time⟩ := compact_motion loc rot h p.spatial p.unit
  refine ⟨weak,weak,time,common_axes rot h,?_,ht⟩
  filter_upwards [hi] with e he
  intro h₀
  exact ⟨he h₀,common_endpoints loc rot h a h₀.1 (G e h₀.1) (same e h₀.1) (test e h₀.1)⟩

/-- A total index for the earlier finite-request interface. The extension
at indices outside the label set is never used in an estimate or identity. -/
def Compose.indexedSite (M : PointMultiplet q.physical V τ) (R : SU2 →* (V ≃ₗ[ℂ] V))
    (encode : Hook.S → τ) (rot : pointRotations M R) (v : ℂ)
    (labels : Z → Momentum → Fin 4 → Λ) (z : Z) (w : Momentum) :
    ℕ → ℝ → physicalSite q z w := by
  classical
  let empty : physicalSite q z w :=
    ⟨0,0,0,0,map_zero _,by rw [map_zero,map_zero],by rw [map_zero,map_zero],
      by rw [map_zero,map_zero,map_zero,add_zero]⟩
  exact if hz : det z (perp z) = 1 then
    if h : compactFields M R encode v (labels z w) hz w then compactSite rot h
    else fun _ _ => empty
  else fun _ _ => empty

theorem Compose.indexed_actual {labels : Z → Momentum → Fin 4 → Λ}
    (rot : pointRotations M R) {hz : det z (perp z) = 1}
    (h : compactFields M R encode v (labels z w) hz w) :
    indexedSite M R encode rot v labels z w = compactSite rot h := by
  classical
  simp only [indexedSite,dif_pos hz,dif_pos h]

#print axioms XuGap.Compose.fields_at_probe
#print axioms XuGap.Compose.indexed_actual
end XuGap
