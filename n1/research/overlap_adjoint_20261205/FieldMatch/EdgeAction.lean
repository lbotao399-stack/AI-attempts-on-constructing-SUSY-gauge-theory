import EdgeNested

/-! # Recovering the boundary action from interior plane covariance on a larger band -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


set_option maxHeartbeats 400000
open Metric Compose
open Continuum (Ops Sector Motion Generators Charges PointFamily)
variable {J : JointSpectrum H} {s : Sector J.resolution.smooth}
    {d e r : ℝ} {z w : ℂ} {X Y : Ops J.resolution.smooth}
    {G : Module.End ℂ J.resolution.smooth}
local notation "Oph" => H →L[ℂ] H
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {L ι : Type} [Group L] [TopologicalSpace L]
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C₀ : MultipletChart Z₀ F}
    {m₀ : Motion s} {g₀ : Generators m₀} {Λ : Type*} {P₀ : PointFamily m₀ Λ}
    (q : Charges g₀ P₀.grade)


open Continuum (hookTests Point space)
variable {A B : Point s} {v : ℂ} {U T : V}

open UniformGradient
variable {φ one : V} {z₀ : Z} {w : Momentum} {ℓ : Fin 4 → Λ}
    {x : ℕ → ℝ → physicalSite q z₀ w}

variable {f : ℝ → ℝ → Op H}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {l : Y →ₗ[ℂ] V}
    {A₀ : Type} [NormedAddCommGroup A₀] [InnerProductSpace ℂ A₀] [FiniteDimensional ℂ A₀]
    {D : SphereModes A₀}

def edge_planes (a : ℝ → Momentum → Op H) (w : Momentum)
    (B : Op H →L[ℂ] ℂ) : Prop :=
  ∃ (n : ℕ) (ρ : Fin n → Momentum ≃ₗᵢ[ℝ] Momentum) (k : Fin n)
      (L : Submodule ℂ ((Fin n → Op H) →L[ℂ] ℂ)),
    (∀ i u, ρ i u 0 = u 0) ∧ ρ k w = w ∧
    six_planes (fun t => cone_orbit ρ (a t)) L ∧
    B.comp (ContinuousLinearMap.proj k) ∈ L

theorem edge_action (hw : ‖w‖ = 1) (h₀ : w 0 = 0)
    (ht : edge_trace C₀ φ z₀ w f) (he : 0 < e) {B : Op H →L[ℂ] ℂ}
    (a : edge_planes (cap_product C₀ φ z₀ e) w B) :
    cap_action (cap_product C₀ φ z₀ e) (fun t => B (f e t)) w B.toLinearMap := by
  obtain ⟨n,ρ,k,L,hρ,hk,six,mem⟩ := a
  refine ⟨n,ρ,k,L,hρ,hk,six,_,mem,rfl,?_⟩
  intro u _ hu
  have hc : Tendsto (fun s => cone_direction w s u) (𝓝[>] (0:ℝ)) (𝓝 w) := by
    have c := (cone_smooth hw h₀ hu 1 ⟨le_refl 0,zero_le_one⟩).continuousAt
    simpa only [cone_start hw] using c.continuousWithinAt (s := Ioi (0:ℝ)) |>.tendsto
  have heq : Tendsto (fun s => ρ k (cone_direction w s u)) (𝓝[>] (0:ℝ)) (𝓝 w) := by
    simpa only [hk,Function.comp_def] using ((ρ k).continuous.tendsto w).comp hc
  have hi : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < ρ k (cone_direction w s u) 0 := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
    rw [hρ]
    exact (cone_upper h₀ hu hs).2
  exact Eventually.of_forall fun t => (B.continuous.tendsto _).comp (ht e he t heq hi)

/-- Only interior covariance is tested. A slightly larger energy band
can contain smooth approximants of a sharply cut vector. -/
def equator_planes (C₀ : MultipletChart Z₀ F) (φ : V) (z₀ : Z)
    (w : Momentum) (d : ℝ) : Prop :=
  ∀ x : J.resolution.smooth, ∀ η, d < η → ∃ e, d ≤ e ∧ e < η ∧
    ∃ B : ℕ → Op H →L[ℂ] ℂ,
      (∀ X, Tendsto (fun i => B i X) atTop (𝓝 (equator_eval J x d X))) ∧
      ∀ i, edge_planes (cap_product C₀ φ z₀ e) w (B i)

theorem edge_eval (J : JointSpectrum H) (x : H) (d : ℝ) (X : Op H) :
    equator_eval J x d X = ⟪J.cut d x,X (J.cut d x)⟫_ℂ := by
  change ⟪x,J.cut d (X (J.cut d x))⟫_ℂ = _
  rw [(J.cut_band d).hermitian]

theorem edge_jets (hw : ‖w‖ = 1) (h₀ : w 0 = 0) (ht : edge_trace C₀ φ z₀ w f)
    (he : 0 < e) {x : H} {B : ℕ → Op H →L[ℂ] ℂ}
    (hb : ∀ X, Tendsto (fun i => B i X) atTop (𝓝 (equator_eval J x d X)))
    (a : ∀ i, edge_planes (cap_product C₀ φ z₀ e) w (B i)) :
    cone_probes (cap_product C₀ φ z₀ e) (f e) w
      ((innerSL ℂ (J.cut d x)).comp (ContinuousLinearMap.apply ℂ H (J.cut d x)))
      (equator_eval J x d) := by
  refine ⟨B,fun i => (B i).toLinearMap,?_,hb,
    fun i => cap_action_jets hw h₀ he.le (edge_action hw h₀ ht he (a i))⟩
  intro X
  have h := hb X
  rw [edge_eval] at h
  exact h

#print axioms XuGap.EnergyUnits.edge_action
#print axioms XuGap.EnergyUnits.edge_eval
#print axioms XuGap.EnergyUnits.edge_jets

end EnergyUnits
end XuGap
