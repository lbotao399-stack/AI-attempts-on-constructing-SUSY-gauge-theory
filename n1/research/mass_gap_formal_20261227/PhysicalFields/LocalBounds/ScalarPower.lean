import LocalBounds.ScalarProfile
import LocalBounds.ScalarCenter
import LocalBounds.AnnularOrder

/-!
# Full-band single scalar estimate on the original spectrum

An annular difference estimate comes from the six null fields.
The constant mode is treated by the physical smear and locality.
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




variable {L : Finset UniformGradient.Chart}

theorem Compose.family_order (loc : F.Local g q.positive hookTests)
    (cyclic : (F.build g q.positive hookTests loc).HilbertCyclic)
    (a : Packet) {i : Λ} (ha : F.parity i = false)
    (hz : (F.point i).form s.Ω s.Ω = 0) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ e ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      ‖operatorTest m e (atScale UniformGradient.shell e ρ) ((F.point i).block e)‖ ≤
        K * e^Δ * Real.sqrt ρ) :
    singlePower (F.point i) Δ := by
  apply annular_power g hΔ _ h
  intro e he
  rw [← F.original g q.positive hookTests loc i e]
  have hw : ((F.build g q.positive hookTests loc).point i).form s.Ω s.Ω = 0 :=
    ((F.point i).regular_fixed (le_refl (0:ℝ)) (s.fix le_rfl) (s.fix le_rfl)).trans hz
  exact mean_point g cyclic a ha hw e he

theorem Compose.scalar_power (loc : F.Local g q.positive hookTests)
    (cyclic : (F.build g q.positive hookTests loc).HilbertCyclic)
    (a : Packet)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (hv : scalarVacuum M encode v) {i : Λ}
    (hs : ∀ f, (F.read g q.positive hookTests i f).act = scalarTest M encode v f)
    (he : F.parity i = false)
    {b : Finset (Probe L)} {labels : Z → Momentum → Fin 4 → Λ}
    (aux : ∀ p ∈ b, nullSample T M encode p (labels p.spinor p.w 1))
    (basis : ∃ p : Probe L, ∀ k, sixAt p k ∈ b) :
    singlePower (F.point i) 2 := by
  obtain ⟨p,hp⟩ := basis
  exact family_order (q := q) loc cyclic a he (scalar_center loc hv hs) (by norm_num)
    (scalar_profile loc a T unit mul strong motion hs p
      (labels := fun k => labels (sixAt p k).spinor (sixAt p k).w 1) (fun k => aux _ (hp k)))

#print axioms XuGap.Compose.family_order
#print axioms XuGap.Compose.scalar_power
end XuGap
