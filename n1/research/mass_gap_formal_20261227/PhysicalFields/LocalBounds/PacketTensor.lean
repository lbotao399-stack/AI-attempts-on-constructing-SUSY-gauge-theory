import LocalBounds.PacketCore
/-! The actual four Cartesian currents and a finite spanning family of
degree-four probes suffice for compact covariance on every direction. -/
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

theorem Compose.current_packets (loc : F.Local g q.positive hookTests)
    (C : Currents (F.build g q.positive hookTests loc))
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    {A : D1.Vec → D1.Vec → V} (raw : PhysicalHook.Primaries M C encode A)
    (w : Spacetime) : vectorCurrent M w ∈ packetSpace M encode read := by
  rw [vector_cart]
  refine (packetSpace M encode read).sum_mem fun j _ =>
    (packetSpace M encode read).smul_mem _ ?_
  apply packet_component (i:=C.axial j) (c:=(Hook.sg j:ℂ)) loc a G same test
  intro f
  rw [raw.axial _ f.property,Currents.J,Fields.read_eq _ _ f.property,
    PointFamily.generator]
  apply LinearMap.ext
  intro v
  rw [LinearMap.smul_apply,LinearMap.smul_apply,Complex.coe_smul]

theorem Compose.current_covariance (loc : F.Local g q.positive hookTests)
    (C : Currents (F.build g q.positive hookTests loc))
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    {A : D1.Vec → D1.Vec → V} (raw : PhysicalHook.Primaries M C encode A)
    (cov : smearCovariant T M encode (vectorCurrent M) (fun h w => spinTest h w)) :
    formCovariant s T read (vectorCurrent M) (fun h w => spinTest h w) :=
  packet_covariance a G same test cov (current_packets loc C a G same test raw)

theorem Compose.quartic_packets (loc : F.Local g q.positive hookTests)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    {S : Finset ℂ} (sp : Submodule.span ℂ (BoostCover.extreme 4 0 '' (↑S : Set ℂ)) = ⊤)
    (tags : ∀ c ∈ S, evenTag M encode (B (fourDotted (1,c)))) (y : BoostCover.Tensor 4 0) :
    B y ∈ packetSpace M encode read := by
  have le : Submodule.span ℂ (BoostCover.extreme 4 0 '' (↑S : Set ℂ)) ≤
      (packetSpace M encode read).comap B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c,hc,rfl⟩
    change B (BoostCover.extreme 4 0 c) ∈ packetSpace M encode read
    rw [←four_chart]
    obtain ⟨i,_,tag⟩ := tags c hc
    apply packet_component (i:=i) (c:=1) loc a G same test
    intro f
    rw [one_smul,tag]
  rw [sp] at le
  exact le (Submodule.mem_top (x:=y))

theorem Compose.quartic_covariance (loc : F.Local g q.positive hookTests)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    {S : Finset ℂ} (sp : Submodule.span ℂ (BoostCover.extreme 4 0 '' (↑S : Set ℂ)) = ⊤)
    (tags : ∀ c ∈ S, evenTag M encode (B (fourDotted (1,c))))
    (cov : smearCovariant T M encode (fun z => B (fourDotted z)) pullSpinor) :
    formCovariant s T read (fun z => B (fourDotted z)) pullSpinor :=
  packet_covariance a G same test cov (fun z => quartic_packets loc a G same test sp tags (fourDotted z))

#print axioms XuGap.Compose.current_packets
#print axioms XuGap.Compose.current_covariance
#print axioms XuGap.Compose.quartic_packets
#print axioms XuGap.Compose.quartic_covariance
end XuGap
