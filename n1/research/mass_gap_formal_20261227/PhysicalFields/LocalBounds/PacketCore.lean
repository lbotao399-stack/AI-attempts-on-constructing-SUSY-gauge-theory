import LocalBounds.AxialLaw
/-! Passage from compact matrix elements to one common finite-band readout.
Only one side of the covariance identity needs packet independence. -/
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

variable {i : Λ} {x : V} {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

def Compose.smearCovariant (T : SL2 → H ≃ₗᵢ[ℂ] H) (M : PointMultiplet q.physical V τ)
    (encode : Hook.S → τ) (X : α → V) (ρ : SL2 → α → α) : Prop :=
  ∀ h i f, HasCompactSupport (Hook.S.val f) →
    ∀ u v x y : D, T h u = (x:H) → T h v = (y:H) →
      ⟪x,D1.tested M (encode (spinTestFunction h f)) (X i) y⟫_ℂ =
        ⟪u,D1.tested M (encode f) (X (ρ h i)) v⟫_ℂ

def Compose.packetSpace (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (read : ℝ → V →ₗ[ℂ] Op H) : Submodule ℂ V where
  carrier := {x | ∀ (b : Packet) e, 0 < e → ∀ u v : D, s.P e u = (u:H) → s.P e v = (v:H) →
    Tendsto (fun k => ⟪u,PhysicalHook.test M (encode (b.probe hookTests k)) x v⟫_ℂ)
      atTop (𝓝 ⟪(u:H),read e x v⟫_ℂ)}
  zero_mem' := by
    intro b e he u v hu hv
    simp
  add_mem' := by
    intro x y hx hy b e he u v hu hv
    simpa only [map_add,LinearMap.add_apply,ContinuousLinearMap.add_apply,inner_add_right]
      using (hx b e he u v hu hv).add (hy b e he u v hu hv)
  smul_mem' := by
    intro c x hx b e he u v hu hv
    simpa only [map_smul,LinearMap.smul_apply,ContinuousLinearMap.smul_apply,inner_smul_right]
      using (hx b e he u v hu hv).const_mul c

theorem Compose.packet_component (loc : F.Local g q.positive hookTests)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    {c : ℂ} (h : ∀ f : hookTests.compact,
      D1.tested M (encode f) x = c • (F.read g q.positive hookTests i f).act) :
    x ∈ packetSpace M encode read := by
  intro b e he u t hu ht
  have lim (p : Packet) :
      Tendsto (fun k => ⟪u,D1.tested M (encode (p.probe hookTests k)) x t⟫_ℂ) atTop
        (𝓝 (c * ⟪(u:H),(F.point i).block e t⟫_ℂ)) := by
    refine ((fixed_label (q:=q) loc p i he hu ht).const_mul c).congr' ?_
    filter_upwards with k
    rw [h ⟨_,p.valid hookTests k⟩,LinearMap.smul_apply,inner_smul_right]
  have id : ⟪(u:H),read e x t⟫_ℂ = c * ⟪(u:H),(F.point i).block e t⟫_ℂ := by
    rw [← (same e he).2]
    refine tendsto_nhds_unique ((fixed_test he (G e he) x hu ht).congr' ?_) (lim a)
    filter_upwards with k
    rw [test]
  rw [id]
  exact lim b

theorem Compose.packet_covariance
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    {X : α → V} {ρ : SL2 → α → α}
    (cov : smearCovariant T M encode X ρ)
    (space : ∀ i, X i ∈ packetSpace M encode read) :
    formCovariant s T read X ρ := by
  intro h i u v x y hx hy e he hu hv fx fy
  have r := fixed_test he (G e he) (X (ρ h i)) hu hv
  rw [(same e he).2] at r
  refine tendsto_nhds_unique ((space i (spinPacket h a) e he x y fx fy).congr' ?_) r
  filter_upwards with k
  rw [test]
  have law := cov h i (a.probe hookTests k) (a.valid hookTests k) u v x y hx hy
  rw [spin_packet_probe] at law
  exact law

#print axioms XuGap.Compose.packet_component
#print axioms XuGap.Compose.packet_covariance
end XuGap
