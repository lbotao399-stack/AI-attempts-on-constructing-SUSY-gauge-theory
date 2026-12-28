import LocalBounds.ReadCollision
import LocalBounds.ActualSegment
import LocalBounds.CompactGap

/-!
# Initial equality from actual products and the common Wilson expansion

Only the finite angular list, the derivative and charge action on the
displayed point fields, and the identification of the three unfiltered
words are required. The integrated displacement and both endpoint
matches are proved, even when the OPE comparison for U holds only
eventually towards collision.
-/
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
    {K : Momentum → UnitGradient D₀ S P E} {fp : FinitePart}
    {u : Fin 2 → ℂ} {L : PointBoost R₀.q} {shell : RotationShell R₀ A' φ J}

def Compose.collisionFamily (K : Momentum → UnitGradient D₀ S P E) (fp : FinitePart)
    (cut : Momentum → ℝ → E →L[ℂ] Op H) (w : Momentum) (e : ℝ) : Z →ₗ[ℂ] Op H :=
  collisionLinear (K w) fp (cut w e)

variable {L₀ : Finset Chart}

theorem Compose.collision_start (loc : F.Local g q.positive hookTests)
    (p : Probe L₀) {d : DottedFrame S p.spinor R₀.q}
    (C : CollisionDescent (K p.w) fp d u L shell)
    (G : AngularMotion D₀ (K p.w).N p.spinor (R₀.along u) R₀.q)
    (U : WilsonWord O) (B₀ : WilsonWord E) (j : Y →ₗ[ℂ] O)
    (out : ℝ → O →L[ℂ] Op H) (cut : Momentum → ℝ → E →L[ℂ] Op H)
    {x : ℕ → ℝ → physicalSite q p.spinor p.w} (hx : siteComponents F ℓ v x)
    (match_ray : ∀ᶠ t in atTop, (∑ k, U.c k t • U.O k) =
      j ((∑ i, u i • (C.U i).localSum () t) + G.U.localSum (D₀.ev (K p.w).w) t))
    (data : ∀ᶠ e : ℝ in lo, ∀ he : e ∈ Ioc (0:ℝ) 1,
      let a := K p.w
      let L₁ := cut p.w e
      (∀ y ∈ ({S.fundamental a.v p.spinor, a.angular fp p.spinor, d.higher a.v} : Set Y),
        out e (j (R₀.along u y)) = bareP g he.1.le p.spinor (L₁ (a.i y))) ∧
      (∀ y ∈ ({C.primitive, G.primitive fp a.w} : Set Y),
        out e (j (R₀.q y)) = bareQ q he.1.le p.spinor (L₁ (a.i y))) ∧
      (∀ᶠ t in atTop, out e (U.field t) = inwardU x e t) ∧
      (∀ t, 0 ≤ t → L₁ ((a.ray p.spinor).field t) = inwardN x e t) ∧
      (∀ t, 0 ≤ t → L₁ (B₀.field t) = inwardM x e t)) :
    startIdentity v p x (collisionFamily K fp cut)
      (fun e => cut p.w e (collisionEven C G B₀))
      (fun e => cut p.w e (collisionHigh (K p.w) d)) := by
  filter_upwards [data] with e he
  intro h
  obtain ⟨hp,hq,hU,hN,hM⟩ := he h
  exact (collision_evaluated C G U B₀ j (out e) (cut p.w e)
    (bareP g h.1.le p.spinor) (bareQ q h.1.le p.spinor)
    (inwardU x e) (inwardN x e) (inwardM x e) match_ray hp hq hU hN hM
    (segment_integral loc p.spatial p.unit hx h)).1

#print axioms XuGap.Compose.collision_start
end XuGap
