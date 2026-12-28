import WeakStart

/-!
# Pass the exact segment identity to unit separation on the lower energy bands
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (Sector Motion Generators PointFamily Charges hookTests Packet)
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

local notation "lo" => 𝓝[>] (0:ℝ)
variable {Ω A B I Y E T W J : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup T] [Module ℂ T]
    [AddCommGroup W] [Module ℂ W]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    {D₀ : AngularExpansion Ω A B} {P : Separated I Y} {S : DottedSpin Y Z}
    {R₀ : RotationFields Y} {A' : RotationTests T} {φ : T →ₗ[ℂ] Y →ₗ[ℂ] W}
    {K : Momentum → UnitGradient D₀ S P E} {fp : FinitePart}
    {u : Fin 2 → ℂ} {L : PointBoost R₀.q} {shell : RotationShell R₀ A' φ J}

variable {L₀ : Finset Chart}

theorem weak_start (loc : F.Local g q.positive hookTests)
    (p : Probe L₀) {d : DottedFrame S p.spinor R₀.q}
    (C : CollisionDescent (K p.w) fp d u L shell)
    (G : AngularMotion D₀ (K p.w).N p.spinor (R₀.along u) R₀.q)
    (B₀ : WilsonWord E) (j : ℝ → Y →ₗ[ℂ] Op H) (cut : Momentum → ℝ → E →L[ℂ] Op H)
    {x : ℕ → ℝ → physicalSite q p.spinor p.w} (hx : siteComponents F ℓ v x)
    (data : ∀ᶠ e : ℝ in lo, ∀ he : e ∈ Ioc (0:ℝ) 1,
      let a := K p.w
      let L₁ := cut p.w e
      (∀ y ∈ ({S.fundamental a.v p.spinor, a.angular fp p.spinor, d.higher a.v} : Set Y),
        j e (R₀.along u y) = bareP g he.1.le p.spinor (L₁ (a.i y))) ∧
      (∀ y ∈ ({C.primitive, G.primitive fp a.w} : Set Y),
        j e (R₀.q y) = bareQ q he.1.le p.spinor (L₁ (a.i y))) ∧
      (fp.HasValue (inwardU x e) (j e (meanComponent fp C.U u + G.U.part fp (D₀.ev a.w)))) ∧
      (∀ t, 0 ≤ t → L₁ ((a.ray p.spinor).field t) = inwardN x e t) ∧
      (∀ t, 0 ≤ t → L₁ (B₀.field t) = inwardM x e t)) :
    startIdentity v p x (collisionFamily K fp cut)
      (fun e => cut p.w e (collisionEven C G B₀))
      (fun e => cut p.w e (collisionHigh (K p.w) d)) := by
  filter_upwards [data] with e he
  intro h
  obtain ⟨hp,hq,hU,hN,hM⟩ := he h
  exact (weak_collision C G B₀ (j e) (cut p.w e)
    (bareP g h.1.le p.spinor) (bareQ q h.1.le p.spinor)
    (inwardU x e) (inwardN x e) (inwardM x e) hU hp hq hN hM
    (segment_integral loc p.spatial p.unit hx h)).1

#print axioms XuGap.EnergyUnits.weak_start
end EnergyUnits
end XuGap
