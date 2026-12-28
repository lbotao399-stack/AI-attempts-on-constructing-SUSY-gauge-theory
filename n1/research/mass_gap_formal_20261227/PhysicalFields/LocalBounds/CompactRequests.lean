import LocalBounds.PhysicalSites

/-!
# Finite requests using only compact single-field identifications

The two finite sets are fixed before any labels, root, rotations,
angular primitive or collision terms are supplied. The names and
unfiltered coefficients depend only on spinor and displacement, not
on the transfer test or the choice between coarse and strict reads.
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

def Compose.from_compact (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (T : Op H) (result : Prop) : Prop :=
  ∃ L : Finset UniformGradient.Chart, Covered L ∧ ∃ tests : Finset (Probe L),
    ∃ N : Finset UniformGradient.Chart, Covered N ∧ ∃ strict : Finset (Probe N),
    ∀ (R : SU2 →* (V ≃ₗ[ℂ] V)) (rot : pointRotations M R) (v : ℂ) (hv : v ≠ 0)
      (labels : Z → Momentum → Fin 4 → Λ) (K : Momentum → ℝ → Z →ₗ[ℂ] Op H)
      (X Y : Z → Momentum → ℝ → Op H),
      (∀ p ∈ tests, ∃ h : compactFields M R encode v (labels p.spinor p.w) (companion p) p.w,
        let x := compactSite rot h
        startIdentity v p x K (X p.spinor p.w) (Y p.spinor p.w) ∧
        transferBounds hv p x (X p.spinor p.w) (Y p.spinor p.w)) →
      (∀ p ∈ strict, ∃ h : compactFields M R encode v (labels p.spinor p.w) (companion p) p.w,
        let x := compactSite rot h
        startIdentity v p x K (X p.spinor p.w) (Y p.spinor p.w) ∧
        transferBounds hv p x (X p.spinor p.w) (Y p.spinor p.w) ∧
        timelikeSites T hv p x x (X p.spinor p.w) (Y p.spinor p.w)) →
      result

theorem Compose.need_compact (loc : F.Local g q.positive hookTests)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    (requests : from_sites (Op H) s.pieces M read T result) :
    from_compact M encode T result := by
  obtain ⟨L,hL,t,N,hN,r,finish⟩ := requests
  refine ⟨L,hL,t,N,hN,r,?_⟩
  intro R rot v hv labels K X Y coarse strict
  refine finish v hv (fieldSeed M encode v) (fieldSeed M encode v) K
    (indexedSite M R encode rot v labels) (indexedSite M R encode rot v labels) X Y ?_ ?_
  · intro p hp
    obtain ⟨h,hi,ht⟩ := coarse p hp
    rw [indexed_actual rot h]
    exact fields_at_probe loc a G same test rot hv p h hi ht
  · intro p hp
    obtain ⟨h,hi,ht,hv'⟩ := strict p hp
    rw [indexed_actual rot h]
    exact ⟨fields_at_probe loc a G same test rot hv p h hi ht,hv'⟩

#print axioms XuGap.Compose.need_compact
end XuGap
