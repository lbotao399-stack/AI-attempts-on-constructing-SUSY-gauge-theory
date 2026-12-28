import LocalBounds.CollisionStart

/-!
# One Wilson expansion for each physical spinor and spatial direction

The canonical even and higher terms live in E before evaluation.
Both sets of requests will use the same two elements at a given pair.
This predicate mentions no cutoff initial identity, derivative,
displacement bound or mass-gap conclusion.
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

def Compose.expansionAt (T W J O : Type*) [AddCommGroup T] [Module ℂ T]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup O] [NormedSpace ℂ O]
    (K : Momentum → UnitGradient D₀ S P E) (fp : FinitePart)
    (cut : Momentum → ℝ → E →L[ℂ] Op H) (ξ : ℂ)
    (z : Z) (w : Momentum) (x : ℕ → ℝ → physicalSite q z w) (X Y₁ : E) : Prop :=
  ∃ (R₀ : RotationFields Y) (A' : RotationTests T) (φ : T →ₗ[ℂ] Y →ₗ[ℂ] W)
    (u : Fin 2 → ℂ) (L : PointBoost R₀.q) (shell : RotationShell R₀ A' φ J)
    (d : DottedFrame S z R₀.q) (C : CollisionDescent (K w) fp d u L shell)
    (G : AngularMotion D₀ (K w).N z (R₀.along u) R₀.q)
    (U : WilsonWord O) (B₀ : WilsonWord E) (j : Y →ₗ[ℂ] O)
    (out : ℝ → O →L[ℂ] Op H),
    C.ξ = ξ ∧ X = collisionEven C G B₀ ∧ Y₁ = collisionHigh (K w) d ∧
    (∀ᶠ t in atTop, (∑ k, U.c k t • U.O k) =
      j ((∑ i, u i • (C.U i).localSum () t) + G.U.localSum (D₀.ev (K w).w) t)) ∧
    (∀ᶠ e : ℝ in lo, ∀ he : e ∈ Ioc (0:ℝ) 1,
      let a := K w
      let L₁ := cut w e
      (∀ y ∈ ({S.fundamental a.v z, a.angular fp z, d.higher a.v} : Set Y),
        out e (j (R₀.along u y)) = bareP g he.1.le z (L₁ (a.i y))) ∧
      (∀ y ∈ ({C.primitive, G.primitive fp a.w} : Set Y),
        out e (j (R₀.q y)) = bareQ q he.1.le z (L₁ (a.i y))) ∧
      (∀ᶠ t in atTop, out e (U.field t) = inwardU x e t) ∧
      (∀ t, 0 ≤ t → L₁ ((a.ray z).field t) = inwardN x e t) ∧
      (∀ t, 0 ≤ t → L₁ (B₀.field t) = inwardM x e t))

theorem Compose.expansion_start {L₀ : Finset Chart} {ξ : ℂ}
    (loc : F.Local g q.positive hookTests) (p : Probe L₀)
    {x : ℕ → ℝ → physicalSite q p.spinor p.w} (hx : siteComponents F ℓ v x)
    {cut : Momentum → ℝ → E →L[ℂ] Op H} {X Y₁ : E}
    (h : expansionAt T W J O K fp cut ξ p.spinor p.w x X Y₁) :
    startIdentity v p x (collisionFamily K fp cut)
      (fun e => cut p.w e X) (fun e => cut p.w e Y₁) := by
  obtain ⟨R₀,A',φ,u,L,shell,d,C,G,U,B₀,j,out,_,rfl,rfl,hm,he⟩ := h
  exact collision_start loc p C G U B₀ j out cut hx hm he

theorem Compose.collision_root {v ξ : ℂ} (hξ : ξ ≠ 0) (hv : v^2 = ξ) : v ≠ 0 := by
  intro h
  apply hξ
  rw [← hv,h,zero_pow (by decide : (2:ℕ) ≠ 0)]

#print axioms XuGap.Compose.expansion_start
#print axioms XuGap.Compose.collision_root
end XuGap
