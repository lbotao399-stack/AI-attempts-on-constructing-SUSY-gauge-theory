import LocalBounds.SiteEstimates

/-!
# A finite request for actual sites

The two finite requests are made before the root, the angular term,
the centered scalar and the velocity smears are chosen. The exact
same functions of the physical spinor and axis occur in both.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

variable {q : Charges g φ} {v : ℂ}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
variable {V τ : Type*} [AddCommGroup V] [Module ℂ V]
    {M : PointMultiplet q.physical V τ} {read : ℝ → V →ₗ[ℂ] Op H}
variable {L : Finset Chart} {p : Probe L} {E : EnergyPieces D H}
    {a b : SingleSeed D} {K : Momentum → ℝ → Z →ₗ[ℂ] Op H}
    {X Y : ℝ → Op H} {x y : ℕ → ℝ → physicalSite q p.spinor p.w}
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

def Compose.atSites (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (E : EnergyPieces D H) (M : PointMultiplet q.physical V τ)
    (read : ℝ → V →ₗ[ℂ] Op H) (hv : v ≠ 0) (a b : SingleSeed D)
    (K : Momentum → ℝ → Z →ₗ[ℂ] Op H) (p : Probe L)
    (x y : ℕ → ℝ → physicalSite q p.spinor p.w) (X Y : ℝ → Op H) : Prop :=
  (∀ j, weakSite B v (x j)) ∧ (∀ j, weakSite B v (y j)) ∧
  timeSites E v x y ∧ sharedAxes a b v x y ∧
  (∀ᶠ e : ℝ in lo, ∀ he : e ∈ Ioc (0:ℝ) 1,
      startWord v x y e =
      partialSum g he.1.le (rayWeights p.spinor) (K p.w e p.spinor) +
      dotted q he.1.le (dottedWeights p.spinor) (X e) +
      partialSum g he.1.le (rayWeights p.spinor) (Y e) ∧
      limUnder atTop (fun j => cutAt s e (x j (1/2)).a) =
      (blocks m.tr read).raw e (diag (odd M) p.spinor) ((1/2:ℝ) • p.w) ∧
      limUnder atTop (fun j => cutAt s e (y j (-(1/2))).a) =
      (blocks m.tr read).raw e (diag (odd M) p.spinor) (-((1/2:ℝ) • p.w))) ∧
  (∃ A : ℝ,
      (∀ ρ ∈ Ioc (0:ℝ) 1,
        (testSix m (inverseAt hv p ρ) (limitSix (separatedSix v x y))).Even ρ A ∧
        (testSix m (inverseAt hv p ρ) (limitSix (separatedSix v x y))).Odd ρ A) ∧
      ∀ᶠ e : ℝ in lo, ∀ ρ ∈ Ioc (0:ℝ) 1,
        ‖operatorTest m e (inverseAt hv p ρ e) (X e)‖ ≤ A * e^3 * √ρ ∧
        ‖operatorTest m e (inverseAt hv p ρ e) (Y e)‖ ≤ A * (e^2 * √e) * (ρ * √ρ))

def Compose.from_sites (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (E : EnergyPieces D H) (M : PointMultiplet q.physical V τ)
    (read : ℝ → V →ₗ[ℂ] Op H) (R : Op H) (result : Prop) : Prop :=
  ∃ L : Finset Chart, Covered L ∧ ∃ tests : Finset (Probe L),
    ∃ N : Finset Chart, Covered N ∧ ∃ strict : Finset (Probe N),
    ∀ (v : ℂ) (hv : v ≠ 0) (a b : SingleSeed D) (K : Momentum → ℝ → Z →ₗ[ℂ] Op H)
      (x y : ∀ z w, ℕ → ℝ → physicalSite q z w) (X Y : Z → Momentum → ℝ → Op H),
      (∀ p ∈ tests,
        atSites B E M (positive read) hv a b K p (x p.spinor p.w) (y p.spinor p.w)
          (X p.spinor p.w) (Y p.spinor p.w)) →
      (∀ p ∈ strict,
        atSites B E M (positive read) hv a b K p (x p.spinor p.w) (y p.spinor p.w)
          (X p.spinor p.w) (Y p.spinor p.w) ∧
        timelikeSites R hv p (x p.spinor p.w) (y p.spinor p.w)
            (X p.spinor p.w) (Y p.spinor p.w)) →
      result

theorem Compose.need_sites (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (M : PointMultiplet q.physical V τ) (align : aligned s E)
    {R : Op H} (hR : ‖R‖ ≤ 1)
    (comm : ∀ e (he : 0 ≤ e) i, Commute R (q.physical.cutQ q.cut he i) ∧
      Commute R (q.physical.cutBar q.cut he i))
    (move : ∀ e (he : 0 ≤ e) i, Commute R (s.right he (g.π i)))
    {result : Prop} (requests : from_tests (Op H) M m.tr read R s.Ω result) :
    from_sites B E M read R result := by
  obtain ⟨L,hL,t,N,hN,r,finish⟩ := requests
  refine ⟨L,hL,t,N,hN,r,?_⟩
  intro v hv a b K x y X Y coarse strict
  refine finish (operatorOrbit m) v (siteGradient (angularSource K) (radialSource s a b)) hv ?_ ?_
  · intro p hp
    obtain ⟨hx,hy,ht,ha,h0,hs⟩ := coarse p hp
    exact (site_estimates hv hR comm move align hx hy ht ha h0 hs).1
  · intro p hp
    obtain ⟨⟨hx,hy,ht,ha,h0,hs⟩,vac⟩ := strict p hp
    exact (site_estimates hv hR comm move align hx hy ht ha h0 hs).2 vac

#print axioms XuGap.Compose.need_sites
end XuGap
