import LocalBounds.DottedRead
import LocalBounds.WeightedExpansion

/-!
# One expansion, including the actual higher-spin components

The higher-spin form list is derived from the very same frame and
source that occur in the primitive, using the physical cut map.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient Spectral
open Continuum (Ops)
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul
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
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] UniformGradient.Op H}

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

def Compose.tensorExpansion (spin : SL2 → H ≃ₗᵢ[ℂ] H) (T W J O : Type*) [AddCommGroup T] [Module ℂ T]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup O] [NormedSpace ℂ O]
    (K : Momentum → UnitGradient D₀ S P E) (fp : FinitePart)
    (cut : Momentum → ℝ → E →L[ℂ] UniformGradient.Op H) (ξ : ℂ)
    (z : Z) (w : Momentum) (x : ℕ → ℝ → physicalSite q z w) (X Y₁ : E) : Prop :=
  ∃ (R₀ : RotationFields Y) (A' : RotationTests T) (φ : T →ₗ[ℂ] Y →ₗ[ℂ] W)
    (u : Fin 2 → ℂ) (L : PointBoost R₀.q) (shell : RotationShell R₀ A' φ J)
    (d : DottedFrame S z R₀.q) (C : CollisionDescent (K w) fp d u L shell)
    (G : AngularMotion D₀ (K w).N z (R₀.along u) R₀.q)
    (U : WilsonWord O) (B₀ : WilsonWord E) (j : Y →ₗ[ℂ] O)
    (out : ℝ → O →L[ℂ] UniformGradient.Op H),
    C.ξ = ξ ∧ X = collisionEven C G B₀ ∧ Y₁ = collisionHigh (K w) d ∧
    (∀ k, d.act (S.component k (K w).v) ≠ 0 →
      tensorCut spin F k (fun e => cut w e ((K w).i (d.act (S.component k (K w).v))))) ∧
    (∀ᶠ t in atTop, (∑ k, U.c k t • U.O k) =
      j ((∑ i, u i • (C.U i).localSum () t) + G.U.localSum (D₀.ev (K w).w) t)) ∧
    (∃ (c : ℝ) (d : ℕ), 0 ≤ c ∧ ∀ e, 0 < e → ‖cut w e‖ ≤ c * (1+e)^d) ∧
    pointExpansion spin F (rayAxis z) 2
      (fun e => cut w e ((K w).i C.primitive + (K w).i (G.primitive fp (K w).w))) ∧
    (∀ e, 0 < e → ∀ t, 0 ≤ t → cut w e (B₀.field t) = inwardM x e t) ∧
    (∀ᶠ e : ℝ in lo, ∀ he : e ∈ Ioc (0:ℝ) 1,
      let a := K w
      let L₁ := cut w e
      (∀ y ∈ ({S.fundamental a.v z, a.angular fp z, d.higher a.v} : Set Y),
        out e (j (R₀.along u y)) = bareP g he.1.le z (L₁ (a.i y))) ∧
      (∀ y ∈ ({C.primitive, G.primitive fp a.w} : Set Y),
        out e (j (R₀.q y)) = bareQ q he.1.le z (L₁ (a.i y))) ∧
      (∀ᶠ t in atTop, out e (U.field t) = inwardU x e t) ∧
      (∀ t, 0 ≤ t → L₁ ((a.ray z).field t) = inwardN x e t))


omit [CompleteSpace E] in
theorem Compose.tensor_expansion (spin : SL2 → H ≃ₗᵢ[ℂ] H)
    (hz : direction z 0 = 1)
    {x : ℕ → ℝ → physicalSite q z w}
    {cut : Momentum → ℝ → E →L[ℂ] UniformGradient.Op H} {X Y₁ : E} {ξ : ℂ}
    (h : tensorExpansion spin T W J O K fp cut ξ z w x X Y₁) :
    weightedExpansion spin T W J O K fp cut ξ z w x X Y₁ ∧
    highComponents spin F (fun e => cut w e Y₁) := by
  obtain ⟨R₀,A',φ,u,L,shell,d,C,G,U,B₀,j,out,hξ,eq,rfl,raw,rest⟩ := h
  refine ⟨⟨R₀,A',φ,u,L,shell,d,C,G,U,B₀,j,out,hξ,eq,rfl,rest⟩,?_⟩
  exact higher_tensor spin hz d (K w).v
    (fun e => (cut w e).toLinearMap.comp (K w).i) raw

#print axioms XuGap.Compose.tensor_expansion
end XuGap
