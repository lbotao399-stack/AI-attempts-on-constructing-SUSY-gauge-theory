import LocalBounds.ChiralAction
import LocalBounds.CutVariation
/-! A boost law for a homogeneous vector implies the law for its actual
charge variation. Both transformed inputs stay in the original band. -/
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

variable {Q : Ops D} {a b : V} {p : Bool} {r : ℝ}

theorem Compose.ray_keeps (q : Charges g F.grade) (hz : det z (perp z) = 1) :
    keepsCut s (rayOp q z) ∧ keepsCut s (rayOp q z).dagger := by
  let S := rayAlgebra q.physical hz
  constructor
  · intro f hf u hu
    exact (S.preserve q.cut hf.le hu 0).1
  · intro f hf u hu
    rw [ray_dagger]
    exact (S.preserve q.cut hf.le hu 0).2

theorem Compose.variation_degree
    (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (hQ : keepsCut s Q) (hR : keepsCut s Q.dagger)
    (wQ : actionWeight (fun n e => T (spinBoost n e)) n r Q.act)
    (wR : actionWeight (fun n e => T (spinBoost n e)) n r Q.dagger.act)
    (action : ∀ f, D1.tested M f b = rotatedAction Q.act p (D1.tested M f a))
    (ha : a ∈ weightSpace s T n read j) :
    b ∈ weightSpace s T n read (j+r) := by
  intro e he u v x y hx hy f hf hu hv hX hY
  have fixed (w : D) (hw : s.P f w = (w:H)) :
      s.P f ((packetWeight r e • w : D):H) = ((packetWeight r e • w : D):H) := by
    rw [Submodule.coe_smul_of_tower,map_smul,hw]
  have left := ha e he (Q.dagger.act u) v (packetWeight r e • Q.dagger.act x) y
    (wR e he u x hx) hy f hf (hR f hf u hu) hv (fixed _ (hR f hf x hX)) hY
  have right := ha e he u (Q.act v) x (packetWeight r e • Q.act y)
    hx (wQ e he v y hy) f hf hu (hQ f hf v hv) hX (fixed _ (hQ f hf y hY))
  have k := cut_variation hf (G f hf) hQ hR action hu hv
  have l := cut_variation hf (G f hf) hQ hR action hX hY
  rw [(same f hf).2] at k l
  simp only [Submodule.coe_smul_of_tower,map_smul,inner_smul_left,inner_smul_right,
    weight_conjugate] at left right
  rw [k,l,left,right,packet_add]
  ring

#print axioms XuGap.Compose.ray_keeps
#print axioms XuGap.Compose.variation_degree
end XuGap
