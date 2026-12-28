import LocalBounds.BandLaw
import LocalBounds.AngularRead
/-! Uncontracted covariance of matrix elements on a common finite band.
A component's degree follows from the action on its tensor arguments. -/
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




variable {α : Type} {n : Spatial} {j : ℝ} {T : SL2 → H ≃ₗᵢ[ℂ] H}


def Compose.weightSpace (s : Sector D) (T : SL2 → H ≃ₗᵢ[ℂ] H) (n : Spatial)
    (read : ℝ → V →ₗ[ℂ] Op H) (j : ℝ) : Submodule ℂ V where
  carrier := {u | bandLaw s T n j (fun f => read f u)}
  zero_mem' := by
    intro e he u v x y hx hy f hf hu hv hx' hy'
    simp
  add_mem' := by
    intro a b ha hb e he u v x y hx hy f hf hu hv hx' hy'
    have h := ha e he u v x y hx hy f hf hu hv hx' hy'
    have k := hb e he u v x y hx hy f hf hu hv hx' hy'
    simp only [map_add,ContinuousLinearMap.add_apply,inner_add_right,h,k,mul_add]
  smul_mem' := by
    intro c a ha e he u v x y hx hy f hf hu hv hx' hy'
    have h := ha e he u v x y hx hy f hf hu hv hx' hy'
    simp only [map_smul,ContinuousLinearMap.smul_apply,inner_smul_right,h]
    ring

def Compose.formCovariant (s : Sector D) (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (read : ℝ → V →ₗ[ℂ] Op H) (X : α → V) (ρ : SL2 → α → α) : Prop :=
  ∀ h i, ∀ u v x y : D, T h u = (x:H) → T h v = (y:H) →
    ∀ f : ℝ, 0 < f → s.P f u = (u:H) → s.P f v = (v:H) →
      s.P f x = (x:H) → s.P f y = (y:H) →
      ⟪(x:H),read f (X i) y⟫_ℂ = ⟪(u:H),read f (X (ρ h i)) v⟫_ℂ

theorem Compose.weight_component {X : α → V} {ρ : SL2 → α → α}
    (cov : formCovariant s T read X ρ) (i : α)
    (h : ∀ e ∈ Ioc (0:ℝ) 1, packetWeight j e • X (ρ (spinBoost n e) i) = X i) :
    X i ∈ weightSpace s T n read j := by
  intro e he u v x y hx hy f hf hu hv hx' hy'
  rw [cov _ i u v x y hx hy f hf hu hv hx' hy',← inner_smul_right,
    ← ContinuousLinearMap.smul_apply,← map_smul,h e he]

theorem Compose.weight_change {P : Point s} {a : V}
    (h : a ∈ weightSpace s T n read j)
    (hp : ∀ f, 0 < f → P.block f = read f a) :
    bandLaw s T n j P.block := by
  intro e he u v x y hx hy f hf hu hv hx' hy'
  rw [hp f hf]
  exact h e he u v x y hx hy f hf hu hv hx' hy'

#print axioms XuGap.Compose.weight_component
#print axioms XuGap.Compose.weight_change
end XuGap
