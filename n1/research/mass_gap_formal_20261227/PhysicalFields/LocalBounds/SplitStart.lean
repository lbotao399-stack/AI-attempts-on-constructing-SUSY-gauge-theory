import LocalBounds.SplitCollision
import LocalBounds.CollisionStart
/-! Assemble the displacement on the actual time-smeared site.
The gradient, angular data and recovery maps can vary with the
separation direction. At a fixed direction the same linear gradient
is used for every spinor. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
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
variable {Ω A B I Y E T W J O : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup T] [Module ℂ T]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup O] [NormedSpace ℂ O]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    {D₀ : AngularExpansion Ω A B} {P : Separated I Y} {S : DottedSpin Y Z}
    {R₀ : RotationFields Y} {A' : RotationTests T} {φ : T →ₗ[ℂ] Y →ₗ[ℂ] W}
    {K : UnitGradient D₀ S P E} {fp : FinitePart}
    {u : Fin 2 → ℂ} {L : PointBoost R₀.q} {shell : RotationShell R₀ A' φ J}


variable {L₀ : Finset Chart} [NormedSpace ℝ O] [CompleteSpace O]

theorem Compose.split_start (loc : F.Local g q.positive hookTests)
    (p : Probe L₀) {d : DottedFrame S p.spinor R₀.q}
    (C : CollisionDescent K fp d u L shell)
    (G : AngularMotion D₀ K.N p.spinor (R₀.along u) R₀.q)
    (B₀ : WilsonWord O) (j : ℝ → Y →ₗ[ℂ] Op H)
    (r : ℝ → E →L[ℂ] Op H) (b : ℝ → O →L[ℂ] Op H)
    {x : ℕ → ℝ → physicalSite q p.spinor p.w} (hx : siteComponents F ℓ v x)
    {Γ : Momentum → ℝ → Z →ₗ[ℂ] Op H}
    (grad : ∀ e, 0 < e → Γ p.w e = bandGradient K fp (j e) (r e))
    (data : ∀ e, ∀ he : e ∈ Ioc (0:ℝ) 1,
      Tendsto (fun t => inwardU x e t - j e (localExpansion C.U G.U u (D₀.ev K.w) t))
        atTop (𝓝 0) ∧
      (∀ y ∈ ({S.fundamental K.v p.spinor, K.angular fp p.spinor, d.higher K.v} : Set Y),
        j e (R₀.along u y) = bareP g he.1.le p.spinor (j e y)) ∧
      (∀ y ∈ ({C.primitive, G.primitive fp K.w} : Set Y),
        j e (R₀.q y) = bareQ q he.1.le p.spinor (j e y)) ∧
      (∀ t, 0 ≤ t → r e ((K.ray p.spinor).field t) = inwardN x e t) ∧
      (∀ t, 0 ≤ t → b e (B₀.field t) = inwardM x e t)) :
    startIdentity v p x Γ
      (fun e => j e (C.primitive + G.primitive fp K.w) + b e (B₀.integrated fp))
      (fun e => j e (d.higher K.v)) := by
  filter_upwards with e
  intro h
  obtain ⟨hu,hp,hq,hn,hm⟩ := data e h
  rw [grad e h.1]
  exact (split_collision C G B₀ (j e) (r e) (b e)
    (bareP g h.1.le p.spinor) (bareQ q h.1.le p.spinor)
    (inwardU x e) (inwardN x e) (inwardM x e) hu hp hq hn hm
    (segment_integral loc p.spatial p.unit hx h)).1

#print axioms XuGap.Compose.split_start
end XuGap
